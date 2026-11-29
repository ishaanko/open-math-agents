import OMAStatements.S_arxiv_2006_13480
import Mathlib

/-!
Disproof of Conjecture 5 of arXiv:2006.13480 at order p = 9.

G is two copies of K5 glued at one vertex: vertices 0..4 form a K5, vertices 4..8 form a K5.
* G is connected (every vertex is adjacent to 4), vertex 4 has degree 8 and every other
  vertex has degree 4, so G is an Euler graph without a vertex of degree 2.
* Cycles of lengths 3, 4, 5 lie in the first K5, giving the types 3, 0, 1 (mod 4).
* A cycle has at most 9 vertices, so the only possible length ≡ 2 (mod 4) is 6. A 6-cycle
  is impossible: every cycle stays inside one K5 (it could pass from one side to the other
  only through vertex 4, twice). This is checked by `decide` over closed walks of length 6.
-/

namespace OMA.D_arxiv_2006_13480

open OMA.S_arxiv_2006_13480

/-- Two K5's sharing vertex 4. -/
def adjR (i j : Fin 9) : Prop :=
  i ≠ j ∧ ((i.val ≤ 4 ∧ j.val ≤ 4) ∨ (4 ≤ i.val ∧ 4 ≤ j.val))

def G : SimpleGraph (Fin 9) where
  Adj := adjR
  symm := ⟨fun i j h => ⟨h.1.symm, by rcases h.2 with h | h <;> omega⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance instDecG : DecidableRel G.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.val ≤ 4 ∧ j.val ≤ 4) ∨ (4 ≤ i.val ∧ 4 ≤ j.val))))

/-- Adjacency of G on vertex values. -/
def adjN (a b : ℕ) : Prop := a ≠ b ∧ ((a ≤ 4 ∧ b ≤ 4) ∨ (4 ≤ a ∧ 4 ≤ b))

instance (a b : ℕ) : Decidable (adjN a b) := inferInstanceAs (Decidable (_ ∧ _))

-- No closed walk of length 6 through six distinct vertices: G has no 6-cycle.
-- The search is split into one predicate per vertex so that `decide` prunes non-edges early.
def P5 (a b c d e : ℕ) : Prop :=
  ∀ f, f < 9 → ¬ (adjN e f ∧ f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ adjN f a)

instance (a b c d e : ℕ) : Decidable (P5 a b c d e) := by unfold P5; infer_instance

def P4 (a b c d : ℕ) : Prop :=
  ∀ e, e < 9 → (adjN d e ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c) → P5 a b c d e

instance (a b c d : ℕ) : Decidable (P4 a b c d) := by unfold P4; infer_instance

def P3 (a b c : ℕ) : Prop := ∀ d, d < 9 → (adjN c d ∧ d ≠ a ∧ d ≠ b) → P4 a b c d

instance (a b c : ℕ) : Decidable (P3 a b c) := by unfold P3; infer_instance

def P2 (a b : ℕ) : Prop := ∀ c, c < 9 → (adjN b c ∧ c ≠ a) → P3 a b c

instance (a b : ℕ) : Decidable (P2 a b) := by unfold P2; infer_instance

def P1 (a : ℕ) : Prop := ∀ b, b < 9 → adjN a b → P2 a b

instance (a : ℕ) : Decidable (P1 a) := by unfold P1; infer_instance

theorem no6 : ∀ a, a < 9 → P1 a := by
  decide +kernel

theorem adj_val {x y : Fin 9} (h : G.Adj x y) : adjN x.val y.val :=
  ⟨fun e => h.1 (Fin.ext e), h.2⟩

theorem types (k : ℕ) (hk : HasCycle G k) : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 3 := by
  obtain ⟨h3, f, hf, hadj⟩ := hk
  have hle : k ≤ 9 := by simpa using Fintype.card_le_of_injective f hf
  interval_cases k <;> try omega
  exfalso
  have ne : ∀ i j : Fin 6, i ≠ j → (f i).val ≠ (f j).val :=
    fun i j hij e => hij (hf (Fin.ext e))
  have h0 := adj_val (hadj 0)
  have h1 := adj_val (hadj 1)
  have h2 := adj_val (hadj 2)
  have h3' := adj_val (hadj 3)
  have h4 := adj_val (hadj 4)
  have h5 := adj_val (hadj 5)
  have r0 : finRotate 6 0 = 1 := by decide
  have r1 : finRotate 6 1 = 2 := by decide
  have r2 : finRotate 6 2 = 3 := by decide
  have r3 : finRotate 6 3 = 4 := by decide
  have r4 : finRotate 6 4 = 5 := by decide
  have r5 : finRotate 6 5 = 0 := by decide
  rw [r0] at h0
  rw [r1] at h1
  rw [r2] at h2
  rw [r3] at h3'
  rw [r4] at h4
  rw [r5] at h5
  exact no6 _ (f 0).isLt _ (f 1).isLt h0 _ (f 2).isLt ⟨h1, ne 2 0 (by decide)⟩
    _ (f 3).isLt ⟨h2, ne 3 0 (by decide), ne 3 1 (by decide)⟩
    _ (f 4).isLt ⟨h3', ne 4 0 (by decide), ne 4 1 (by decide), ne 4 2 (by decide)⟩
    _ (f 5).isLt ⟨h4, ne 5 0 (by decide), ne 5 1 (by decide), ne 5 2 (by decide),
      ne 5 3 (by decide), h5⟩

theorem c3 : HasCycle G 3 :=
  ⟨by norm_num, fun i => ⟨i.val, by omega⟩, by decide, by decide⟩

theorem c4 : HasCycle G 4 :=
  ⟨by norm_num, fun i => ⟨i.val, by omega⟩, by decide, by decide⟩

theorem c5 : HasCycle G 5 :=
  ⟨by norm_num, fun i => ⟨i.val, by omega⟩, by decide, by decide⟩

theorem conn : G.Connected := by
  have h4 : ∀ u : Fin 9, G.Reachable u 4 := by
    intro u
    by_cases hu : u = 4
    · subst hu; exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      refine ⟨hu, ?_⟩
      omega
  exact ⟨fun u v => (h4 u).trans (h4 v).symm⟩

theorem even_deg : ∀ v : Fin 9, Even (G.degree v) := by decide +kernel

theorem no_deg2 : ∀ v : Fin 9, G.degree v ≠ 2 := by decide +kernel

theorem inE : InE013 G :=
  ⟨conn, even_deg, types, ⟨4, c4, rfl⟩, ⟨5, c5, rfl⟩, ⟨3, c3, rfl⟩⟩

end OMA.D_arxiv_2006_13480

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2006_13480.main) := by
  intro h
  obtain ⟨v, hv⟩ := h 9 OMA.D_arxiv_2006_13480.G (by norm_num) OMA.D_arxiv_2006_13480.inE
  exact OMA.D_arxiv_2006_13480.no_deg2 v hv
