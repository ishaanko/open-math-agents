import OMAStatements.S_arxiv_1812_01940
import Mathlib

/-!
Disproof of Conjecture 1.3 of Wang and Yang at r = 3, k = 4, n = 6.

The conjecture predicts ex_3(6; L_{6,4}) = max(binom(5,3), binom(6,3) - binom(5,3)) = 10.
The 3-graph H on {0,...,5} whose edges are {0,1,2} and the ten triples with at least two
vertices in T = {3,4,5} has 11 edges and no tight linear forest with 4 edges: such a forest
needs 4 + 2 * (number of paths) ≤ 6 vertices, so it is one tight path a b c d e f through all
six vertices, and `key` checks by `decide` that no ordering of the vertices has all of
abc, bcd, cde, def in H. (By hand: abc and def cannot both meet T twice since |T| = 3, so one
of them is {0,1,2}, and then its neighbouring window has at most one vertex in T.)
-/

namespace OMA.D_arxiv_1812_01940

open OMA.S_arxiv_1812_01940

/-- Edge predicate of the counterexample. -/
def good (e : Finset (Fin 6)) : Prop :=
  e.card = 3 ∧ (e = {0, 1, 2} ∨ 2 ≤ (e.filter (fun x : Fin 6 => 3 ≤ x.val)).card)

instance : DecidablePred good := fun e => by unfold good; infer_instance

/-- The counterexample hypergraph. -/
def H : Finset (Finset (Fin 6)) := Finset.univ.filter good

theorem H_card : H.card = 11 := by decide

theorem mem_H (e : Finset (Fin 6)) : e ∈ H ↔ good e := by simp [H]

theorem key : ∀ a b c : Fin 6, good [a, b, c].toFinset → ∀ d : Fin 6, good [b, c, d].toFinset →
    ∀ e : Fin 6, good [c, d, e].toFinset → ∀ f : Fin 6, good [d, e, f].toFinset →
    ¬ [a, b, c, d, e, f].Nodup := by
  decide

theorem len_eq {α : Type} (P : List (List α)) (h : ∀ p ∈ P, 3 ≤ p.length) :
    (P.map (fun p => p.length + 1 - 3)).sum + 2 * P.length = P.flatten.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have hp := h p (by simp)
    have ih' := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
      List.length_append]
    omega

theorem free : ¬ ContainsForest 3 4 H := by
  rintro ⟨P, hnd, hlen, hsum, hmem⟩
  have h1 := len_eq P hlen
  have h2 : P.flatten.length ≤ 6 := by
    simpa using hnd.length_le_card
  rw [hsum] at h1
  have h3 : P.length ≤ 1 := by omega
  match P, hnd, hlen, hmem, hsum, h1, h3 with
  | [], _, _, _, hs, _, _ => simp at hs
  | _ :: _ :: _, _, _, _, _, _, h3 => simp at h3
  | [l], hnd, _, hmem, _, h1, _ =>
    have hl : l.length = 6 := by simp at h1; omega
    match l, hl, hnd, hmem with
    | [a, b, c, d, e, f], _, hnd, hmem =>
      have hw : ∀ w ∈ windows 3 [a, b, c, d, e, f], good w := fun w hw =>
        (mem_H w).1 (hmem _ (by simp) w hw)
      have hw' : windows 3 [a, b, c, d, e, f] =
          [[a, b, c].toFinset, [b, c, d].toFinset, [c, d, e].toFinset, [d, e, f].toFinset] := rfl
      rw [hw'] at hw
      exact key a b c (hw _ (by simp)) d (hw _ (by simp)) e (hw _ (by simp)) f (hw _ (by simp))
        (by simpa using hnd)

theorem ex_ge : 11 ≤ ex 3 6 4 := by
  apply le_csSup
  · refine ⟨2 ^ 6, ?_⟩
    rintro m ⟨G, -, -, rfl⟩
    simpa using Finset.card_le_univ G
  · refine ⟨H, fun e he => ((mem_H e).1 he).1, free, H_card⟩

end OMA.D_arxiv_1812_01940

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_01940.main) := by
  intro h
  have h1 := h 3 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := OMA.D_arxiv_1812_01940.ex_ge
  rw [h1] at h2
  simp [Nat.choose] at h2
