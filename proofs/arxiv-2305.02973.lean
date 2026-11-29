import OMAStatements.S_arxiv_2305_02973
import Mathlib

/-!
Disproof of Conjecture 5.1 of Mondal, Mukherjee and Saha (arXiv:2305.02973).

`W` below is a gradient vector field on M₇ with one critical 0-simplex, one critical
1-simplex and 21 critical 2-simplices (23 in all, the least the Morse inequalities allow,
since H₁(M₇) = ℤ₃ and b₂ = 20). It consists of 20 pairs (vertex, edge) along a spanning
tree of the 1-skeleton and 84 pairs (edge, triangle) given by a sequence of elementary
collapses of M₇ with 21 triangles removed. Dropping the last (edge, triangle) pair gives
a gradient vector field `V` with 1, 2 and 22 critical simplices of dimensions 0, 1, 2,
as in Conjecture 5.1, and `V` is not optimal since 25 > 23.

Acyclicity: the list is ordered so that no V-path step goes from a pair to a later pair;
the position in the list then strictly decreases along a V-path. All finite checks are by
`decide`; disjointness of edges is tested through the size of their union.
-/

namespace OMA.M7Disproof

open OMA.S_arxiv_2305_02973

/-- The gradient vector field W (20 vertex-edge pairs, then 84 edge-triangle pairs). -/
def Wl : List (Simplex × Simplex) := [
  ({{2,3}}, {{0,1},{2,3}}),
  ({{1,4}}, {{1,4},{2,3}}),
  ({{2,5}}, {{1,4},{2,5}}),
  ({{1,3}}, {{1,3},{2,5}}),
  ({{0,4}}, {{0,4},{1,3}}),
  ({{0,6}}, {{0,6},{2,5}}),
  ({{3,5}}, {{1,4},{3,5}}),
  ({{0,3}}, {{0,3},{1,4}}),
  ({{5,6}}, {{0,4},{5,6}}),
  ({{2,4}}, {{0,6},{2,4}}),
  ({{2,6}}, {{2,6},{3,5}}),
  ({{1,6}}, {{0,3},{1,6}}),
  ({{1,2}}, {{1,2},{5,6}}),
  ({{0,2}}, {{0,2},{5,6}}),
  ({{1,5}}, {{1,5},{2,4}}),
  ({{0,5}}, {{0,5},{2,6}}),
  ({{4,5}}, {{1,3},{4,5}}),
  ({{3,4}}, {{1,6},{3,4}}),
  ({{3,6}}, {{2,5},{3,6}}),
  ({{4,6}}, {{0,3},{4,6}}),
  ({{0,6},{1,3}}, {{0,6},{1,3},{2,5}}),
  ({{1,3},{2,4}}, {{0,6},{1,3},{2,4}}),
  ({{1,3},{5,6}}, {{0,4},{1,3},{5,6}}),
  ({{2,4},{5,6}}, {{1,3},{2,4},{5,6}}),
  ({{0,3},{5,6}}, {{0,3},{1,4},{5,6}}),
  ({{0,6},{1,4}}, {{0,6},{1,4},{2,5}}),
  ({{0,3},{2,5}}, {{0,3},{1,4},{2,5}}),
  ({{0,3},{2,4}}, {{0,3},{2,4},{5,6}}),
  ({{0,6},{3,5}}, {{0,6},{1,4},{3,5}}),
  ({{1,6},{2,5}}, {{0,3},{1,6},{2,5}}),
  ({{0,4},{2,5}}, {{0,4},{1,3},{2,5}}),
  ({{1,6},{2,4}}, {{0,3},{1,6},{2,4}}),
  ({{2,4},{3,5}}, {{0,6},{2,4},{3,5}}),
  ({{0,4},{1,6}}, {{0,4},{1,6},{2,5}}),
  ({{1,6},{3,5}}, {{1,6},{2,4},{3,5}}),
  ({{0,4},{3,5}}, {{0,4},{1,6},{3,5}}),
  ({{0,4},{2,6}}, {{0,4},{2,6},{3,5}}),
  ({{2,3},{5,6}}, {{1,4},{2,3},{5,6}}),
  ({{1,3},{2,6}}, {{0,4},{1,3},{2,6}}),
  ({{0,4},{2,3}}, {{0,4},{2,3},{5,6}}),
  ({{0,6},{2,3}}, {{0,6},{1,4},{2,3}}),
  ({{0,6},{4,5}}, {{0,6},{1,3},{4,5}}),
  ({{0,5},{1,3}}, {{0,5},{1,3},{2,6}}),
  ({{1,6},{2,3}}, {{0,4},{1,6},{2,3}}),
  ({{2,3},{4,5}}, {{0,6},{2,3},{4,5}}),
  ({{0,5},{2,4}}, {{0,5},{1,3},{2,4}}),
  ({{1,6},{4,5}}, {{1,6},{2,3},{4,5}}),
  ({{1,4},{2,6}}, {{1,4},{2,6},{3,5}}),
  ({{0,5},{1,6}}, {{0,5},{1,6},{2,4}}),
  ({{0,3},{4,5}}, {{0,3},{1,6},{4,5}}),
  ({{2,6},{4,5}}, {{1,3},{2,6},{4,5}}),
  ({{0,2},{1,4}}, {{0,2},{1,4},{5,6}}),
  ({{0,4},{1,2}}, {{0,4},{1,2},{5,6}}),
  ({{0,4},{3,6}}, {{0,4},{2,5},{3,6}}),
  ({{0,5},{1,4}}, {{0,5},{1,4},{2,6}}),
  ({{1,4},{3,6}}, {{1,4},{2,5},{3,6}}),
  ({{0,5},{3,4}}, {{0,5},{1,6},{3,4}}),
  ({{0,3},{2,6}}, {{0,3},{2,6},{4,5}}),
  ({{0,3},{1,5}}, {{0,3},{1,5},{2,4}}),
  ({{0,2},{3,5}}, {{0,2},{1,4},{3,5}}),
  ({{1,2},{3,6}}, {{0,4},{1,2},{3,6}}),
  ({{0,5},{3,6}}, {{0,5},{1,4},{3,6}}),
  ({{2,6},{3,4}}, {{0,5},{2,6},{3,4}}),
  ({{1,5},{2,6}}, {{0,3},{1,5},{2,6}}),
  ({{0,2},{1,6}}, {{0,2},{1,6},{3,5}}),
  ({{0,5},{1,2}}, {{0,5},{1,2},{3,6}}),
  ({{1,5},{3,4}}, {{1,5},{2,6},{3,4}}),
  ({{0,6},{1,5}}, {{0,6},{1,5},{2,4}}),
  ({{0,2},{3,4}}, {{0,2},{1,6},{3,4}}),
  ({{1,2},{3,4}}, {{0,5},{1,2},{3,4}}),
  ({{0,6},{3,4}}, {{0,6},{1,5},{3,4}}),
  ({{0,1},{4,5}}, {{0,1},{2,3},{4,5}}),
  ({{0,2},{1,5}}, {{0,2},{1,5},{3,4}}),
  ({{1,5},{4,6}}, {{0,3},{1,5},{4,6}}),
  ({{0,6},{1,2}}, {{0,6},{1,2},{3,4}}),
  ({{0,1},{2,6}}, {{0,1},{2,6},{4,5}}),
  ({{0,2},{4,6}}, {{0,2},{1,5},{4,6}}),
  ({{0,2},{3,6}}, {{0,2},{1,4},{3,6}}),
  ({{1,2},{4,5}}, {{0,6},{1,2},{4,5}}),
  ({{0,1},{5,6}}, {{0,1},{2,3},{5,6}}),
  ({{3,4},{5,6}}, {{0,2},{3,4},{5,6}}),
  ({{2,5},{4,6}}, {{0,3},{2,5},{4,6}}),
  ({{0,1},{3,5}}, {{0,1},{2,6},{3,5}}),
  ({{3,5},{4,6}}, {{0,2},{3,5},{4,6}}),
  ({{1,5},{3,6}}, {{0,2},{1,5},{3,6}}),
  ({{3,6},{4,5}}, {{1,2},{3,6},{4,5}}),
  ({{0,1},{3,4}}, {{0,1},{3,4},{5,6}}),
  ({{2,5},{3,4}}, {{0,6},{2,5},{3,4}}),
  ({{1,3},{4,6}}, {{1,3},{2,5},{4,6}}),
  ({{0,1},{4,6}}, {{0,1},{3,5},{4,6}}),
  ({{0,3},{1,2}}, {{0,3},{1,2},{5,6}}),
  ({{0,2},{4,5}}, {{0,2},{1,6},{4,5}}),
  ({{0,4},{1,5}}, {{0,4},{1,5},{3,6}}),
  ({{1,5},{2,3}}, {{0,6},{1,5},{2,3}}),
  ({{0,1},{3,6}}, {{0,1},{3,6},{4,5}}),
  ({{0,1},{2,5}}, {{0,1},{2,5},{3,4}}),
  ({{1,2},{3,5}}, {{0,6},{1,2},{3,5}}),
  ({{0,1},{2,4}}, {{0,1},{2,4},{3,5}}),
  ({{2,4},{3,6}}, {{1,5},{2,4},{3,6}}),
  ({{0,5},{4,6}}, {{0,5},{1,3},{4,6}}),
  ({{2,3},{4,6}}, {{0,1},{2,3},{4,6}}),
  ({{0,5},{2,3}}, {{0,5},{1,6},{2,3}}),
  ({{1,2},{4,6}}, {{0,3},{1,2},{4,6}}),
  ({{0,2},{1,3}}, {{0,2},{1,3},{4,5}})]

/-- V: W without its last (edge, triangle) pair. -/
def Vl : List (Simplex × Simplex) := Wl.dropLast

/-- The 21 edges of K₇. -/
def edges : Finset (Finset (Fin 7)) := Finset.univ.powersetCard 2

/-- A cheap test for a matching: σ is a set of edges whose union has 2|σ| points. -/
def Good (σ : Simplex) : Prop := σ ⊆ edges ∧ (σ.biUnion id).card = 2 * σ.card

instance (σ : Simplex) : Decidable (Good σ) := by unfold Good; infer_instance

/-- All simplices of M₇, the empty one included. -/
def allS : Finset Simplex := (Finset.range 4).biUnion (fun k => (edges.powersetCard k).filter Good)

theorem mem_edges (e : Finset (Fin 7)) : e ∈ edges ↔ e.card = 2 := by
  simp [edges, Finset.mem_powersetCard]

theorem card_biUnion_two (σ : Simplex) (h : ∀ e ∈ σ, e.card = 2) :
    ∑ e ∈ σ, e.card = 2 * σ.card := by
  rw [Finset.sum_congr rfl h]; simp [mul_comm]

theorem good_of_isSimplex (σ : Simplex) (h : IsSimplex σ) : Good σ := by
  refine ⟨fun e he => (mem_edges e).mpr (h.1 e he), ?_⟩
  rw [Finset.card_biUnion (fun a ha b hb hab => h.2 ha hb hab)]
  exact card_biUnion_two σ h.1

theorem isSimplex_of_good (σ : Simplex) (h : Good σ) : IsSimplex σ := by
  have h2 : ∀ e ∈ σ, e.card = 2 := fun e he => (mem_edges e).mp (h.1 he)
  refine ⟨h2, ?_⟩
  intro a ha b hb hab
  by_contra hd
  rw [Function.onFun, Finset.not_disjoint_iff_nonempty_inter] at hd
  set r := (σ.erase a).erase b with hr
  have hb' : b ∈ σ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have hσ : σ = insert a (insert b r) := by
    rw [hr, Finset.insert_erase hb', Finset.insert_erase ha]
  have hrc : r.card + 2 = σ.card := by
    rw [hr, Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    have : 2 ≤ σ.card := by
      have := Finset.card_le_card (show ({a, b} : Finset _) ⊆ σ by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      rwa [Finset.card_pair hab] at this
    omega
  have hr2 : ∀ e ∈ r, e.card = 2 := fun e he =>
    h2 e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
  have h3 : (r.biUnion id).card ≤ 2 * r.card :=
    (Finset.card_biUnion_le).trans (card_biUnion_two r hr2).le
  have h4 : (a ∪ b).card ≤ 3 := by
    have hu := Finset.card_union_add_card_inter a b
    have hpos : 0 < (a ∩ b).card := Finset.card_pos.mpr hd
    rw [h2 a ha, h2 b hb] at hu
    omega
  have h5 : (σ.biUnion id).card ≤ (a ∪ b).card + (r.biUnion id).card := by
    rw [hσ, Finset.biUnion_insert, Finset.biUnion_insert, ← Finset.union_assoc]
    exact Finset.card_union_le _ _
  have := h.2
  omega

theorem isSimplex_iff (σ : Simplex) : IsSimplex σ ↔ σ ∈ allS := by
  constructor
  · intro h
    have hg := good_of_isSimplex σ h
    have h3 : σ.card ≤ 3 := by
      have : (σ.biUnion id).card ≤ 7 := by simpa using Finset.card_le_univ (σ.biUnion id)
      have := hg.2
      omega
    simp only [allS, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_powersetCard]
    exact ⟨σ.card, by omega, ⟨hg.1, rfl⟩, hg⟩
  · intro h
    simp only [allS, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter] at h
    obtain ⟨k, -, -, hg⟩ := h
    exact isSimplex_of_good σ hg

/-- Two pairs share no simplex. -/
def Rel (p q : Simplex × Simplex) : Prop := p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

instance : Std.Symm Rel := ⟨fun _ _ h => ⟨fun e => h.1 e.symm, fun e => h.2.2.1 e.symm,
  fun e => h.2.1 e.symm, fun e => h.2.2.2 e.symm⟩⟩

/-- A V-path step from pair q to pair p (p.1 is another same-size face of q.2). -/
def Step (q p : Simplex × Simplex) : Prop := p.1 ⊆ q.2 ∧ p.1.card = q.1.card ∧ p.1 ≠ q.1

/-- The facts checked by computation on each pair. -/
def PairOK (p : Simplex × Simplex) : Prop :=
  Good p.1 ∧ Good p.2 ∧ p.1 ⊂ p.2 ∧ p.2.card = p.1.card + 1 ∧ p.1.Nonempty

theorem dvf (L : List (Simplex × Simplex)) (h1 : ∀ p ∈ L, PairOK p)
    (h2 : L.Pairwise Rel) : IsDiscreteVectorField L.toFinset := by
  refine ⟨fun p hp => ?_, fun σ => ?_⟩
  · have := h1 p (List.mem_toFinset.mp hp)
    exact ⟨isSimplex_of_good _ this.1, isSimplex_of_good _ this.2.1, this.2.2.1, this.2.2.2.1⟩
  · rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, List.mem_toFinset] at ha hb
    by_contra hab
    obtain ⟨r1, r2, r3, r4⟩ := h2.forall ha.1 hb.1 hab
    rcases ha.2 with h | h <;> rcases hb.2 with h' | h'
    · exact r1 (h.trans h'.symm)
    · exact r2 (h.trans h'.symm)
    · exact r3 (h.trans h'.symm)
    · exact r4 (h.trans h'.symm)

theorem step_lt (L : List (Simplex × Simplex)) (h : L.Pairwise (fun q p => ¬ Step q p))
    (q p : Simplex × Simplex) (hq : q ∈ L) (hp : p ∈ L) (hs : Step q p) :
    L.idxOf p < L.idxOf q := by
  rcases lt_trichotomy (L.idxOf p) (L.idxOf q) with hlt | heq | hgt
  · exact hlt
  · exact absurd (congrArg Prod.fst ((List.idxOf_inj hp).mp heq)) hs.2.2
  · have hq' := List.idxOf_lt_length_of_mem hq
    have hp' := List.idxOf_lt_length_of_mem hp
    have := List.pairwise_iff_getElem.mp h _ _ hq' hp' hgt
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    exact absurd hs this

theorem noClosed (L : List (Simplex × Simplex)) (h : L.Pairwise (fun q p => ¬ Step q p)) :
    ¬ HasClosedPath L.toFinset := by
  rintro ⟨k, α, β, hp, hc⟩
  let P : ℕ → Simplex × Simplex := fun i => if i ≤ k then (α i, β i) else (α 0, β 0)
  have mem : ∀ i, P i ∈ L := by
    intro i
    simp only [P]
    split_ifs with hi
    · exact List.mem_toFinset.mp (hp i hi).1
    · exact List.mem_toFinset.mp (hp 0 (Nat.zero_le _)).1
  have fst : ∀ i ≤ k + 1, (P i).1 = α i := by
    intro i hi
    simp only [P]
    split_ifs with h'
    · rfl
    · have : i = k + 1 := by omega
      subst this; exact hc.symm
  have step : ∀ i ≤ k, L.idxOf (P (i + 1)) < L.idxOf (P i) := by
    intro i hi
    apply step_lt L h _ _ (mem i) (mem (i + 1))
    obtain ⟨-, s, c, n⟩ := hp i hi
    have e1 : P i = (α i, β i) := by simp [P, hi]
    rw [e1]
    unfold Step
    rw [fst (i + 1) (by omega)]
    exact ⟨s, c, n⟩
  have key : ∀ i ≤ k + 1, L.idxOf (P i) + i ≤ L.idxOf (P 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have a := ih (by omega)
      have b := step i (by omega)
      omega
  have := key (k + 1) le_rfl
  have e : P (k + 1) = P 0 := by
    simp only [P]
    rw [if_neg (by omega), if_pos (Nat.zero_le _)]
  rw [e] at this
  omega

/-- The simplices occurring in some pair. -/
def cells (L : List (Simplex × Simplex)) : List Simplex := L.map Prod.fst ++ L.map Prod.snd

theorem crit_iff (L : List (Simplex × Simplex)) (h1 : ∀ p ∈ L, PairOK p) (σ : Simplex) :
    IsCritical L.toFinset σ ↔ σ.Nonempty ∧ σ ∉ cells L := by
  simp only [IsCritical, cells, List.mem_toFinset, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨hn, h | ⟨-, h⟩⟩
    · refine ⟨hn, ?_⟩
      rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact (h p hp).1 rfl
      · exact (h p hp).2 rfl
    · exact absurd (h1 _ h).2.2.2.2 (by simp)
  · rintro ⟨hn, h⟩
    refine ⟨hn, Or.inl fun p hp => ⟨fun e => h (Or.inl ⟨p, hp, e⟩),
      fun e => h (Or.inr ⟨p, hp, e⟩)⟩⟩

theorem cells_nodup (L : List (Simplex × Simplex)) (h1 : ∀ p ∈ L, PairOK p)
    (h2 : L.Pairwise Rel) : (cells L).Nodup := by
  unfold cells
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact List.Pairwise.map _ (fun _ _ h => h.1) h2
  · exact List.Pairwise.map _ (fun _ _ h => h.2.2.2) h2
  · intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    by_cases hpq : p = q
    · subst hpq
      exact (h1 p hp).2.2.1.ne hab
    · exact (h2.forall hp hq hpq).2.1 hab

theorem count (L : List (Simplex × Simplex)) (h1 : ∀ p ∈ L, PairOK p) (h2 : L.Pairwise Rel)
    (P : Simplex → Prop) [DecidablePred P] (hP : ∀ σ, P σ → σ.Nonempty) :
    Set.ncard {σ : Simplex | IsSimplex σ ∧ P σ ∧ IsCritical L.toFinset σ} =
      (allS.filter P).card - ((cells L).filter (fun τ => decide (P τ))).length := by
  have hsub : ((cells L).filter (fun τ => decide (P τ))).toFinset ⊆ allS.filter P := by
    intro τ hτ
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, cells, List.mem_append,
      List.mem_map] at hτ
    obtain ⟨hc, hpτ⟩ := hτ
    refine Finset.mem_filter.mpr ⟨(isSimplex_iff τ).mp ?_, hpτ⟩
    rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact isSimplex_of_good _ (h1 p hp).1
    · exact isSimplex_of_good _ (h1 p hp).2.1
  have hset : {σ : Simplex | IsSimplex σ ∧ P σ ∧ IsCritical L.toFinset σ} =
      ↑(allS.filter P \ ((cells L).filter (fun τ => decide (P τ))).toFinset) := by
    ext σ
    simp only [Set.mem_setOf_eq, Finset.coe_sdiff, Finset.coe_filter, Set.mem_diff,
      List.coe_toFinset, List.mem_filter, decide_eq_true_eq, isSimplex_iff, crit_iff L h1]
    constructor
    · rintro ⟨hs, hp, -, hn⟩
      exact ⟨⟨hs, hp⟩, fun h => hn h.1⟩
    · rintro ⟨⟨hs, hp⟩, hn⟩
      exact ⟨hs, hp, hP σ hp, fun h => hn ⟨h, hp⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hsub,
    List.toFinset_card_of_nodup ((cells_nodup L h1 h2).filter _)]

theorem numCritDim_eq (L : List (Simplex × Simplex)) (h1 : ∀ p ∈ L, PairOK p)
    (h2 : L.Pairwise Rel) (d : ℕ) :
    numCritDim L.toFinset d = (allS.filter (fun σ => σ.card = d + 1)).card -
      ((cells L).filter (fun τ => decide (τ.card = d + 1))).length :=
  count L h1 h2 _ (fun σ h => Finset.card_pos.mp (by omega))

theorem numCrit_eq (L : List (Simplex × Simplex)) (h1 : ∀ p ∈ L, PairOK p)
    (h2 : L.Pairwise Rel) :
    numCrit L.toFinset = (allS.filter (fun σ => σ.Nonempty)).card -
      ((cells L).filter (fun τ => decide τ.Nonempty)).length := by
  rw [← count L h1 h2 _ (fun σ h => h)]
  unfold numCrit
  congr 1
  ext σ
  simp only [Set.mem_setOf_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem card_allS_filter (P : Simplex → Prop) [DecidablePred P] :
    (allS.filter P).card = ∑ k ∈ Finset.range 4,
      ((edges.powersetCard k).filter (fun σ => (σ.biUnion id).card = 2 * σ.card ∧ P σ)).card := by
  rw [allS, Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr (fun σ hσ => ?_)
    simp only [Good, (Finset.mem_powersetCard.mp hσ).1, true_and]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro σ hi hj
    have a := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).2
    have b := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).2
    exact hij (a.symm.trans b)

theorem W_ok : ∀ p ∈ Wl, PairOK p := by
  simp only [Wl, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  unfold PairOK
  and_intros <;> decide +kernel

theorem W_rel : Wl.Pairwise Rel := by unfold Rel; decide +kernel

theorem W_ord : Wl.Pairwise (fun q p => ¬ Step q p) := by unfold Step; decide +kernel

theorem V_ok : ∀ p ∈ Vl, PairOK p := fun p hp => W_ok p ((List.dropLast_sublist Wl).subset hp)

theorem V_rel : Vl.Pairwise Rel := W_rel.sublist (List.dropLast_sublist Wl)

theorem V_ord : Vl.Pairwise (fun q p => ¬ Step q p) := W_ord.sublist (List.dropLast_sublist Wl)

theorem W_grad : IsGradient Wl.toFinset := ⟨dvf Wl W_ok W_rel, noClosed Wl W_ord⟩

theorem V_grad : IsGradient Vl.toFinset := ⟨dvf Vl V_ok V_rel, noClosed Vl V_ord⟩

theorem n1 : (allS.filter (fun σ => σ.card = 0 + 1)).card = 21 := by
  rw [card_allS_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  decide +kernel

theorem n2 : (allS.filter (fun σ => σ.card = 1 + 1)).card = 105 := by
  rw [card_allS_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  decide +kernel

theorem n3 : (allS.filter (fun σ => σ.card = 2 + 1)).card = 105 := by
  rw [card_allS_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  decide +kernel

theorem n0 : (allS.filter (fun σ => σ.Nonempty)).card = 231 := by
  rw [card_allS_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  decide +kernel

theorem V_c0 : numCritDim Vl.toFinset 0 = 1 := by
  rw [numCritDim_eq Vl V_ok V_rel, n1]; decide +kernel

theorem V_c1 : numCritDim Vl.toFinset 1 = 2 := by
  rw [numCritDim_eq Vl V_ok V_rel, n2]; decide +kernel

theorem V_c2 : numCritDim Vl.toFinset 2 = 22 := by
  rw [numCritDim_eq Vl V_ok V_rel, n3]; decide +kernel

theorem V_crit : numCrit Vl.toFinset = 25 := by
  rw [numCrit_eq Vl V_ok V_rel, n0]; decide +kernel

theorem W_crit : numCrit Wl.toFinset = 23 := by
  rw [numCrit_eq Wl W_ok W_rel, n0]; decide +kernel

end OMA.M7Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2305_02973.main) := by
  intro h
  have hV := h _ OMA.M7Disproof.V_grad OMA.M7Disproof.V_c2 OMA.M7Disproof.V_c1
    OMA.M7Disproof.V_c0
  have := hV.2 _ OMA.M7Disproof.W_grad
  rw [OMA.M7Disproof.V_crit, OMA.M7Disproof.W_crit] at this
  omega
