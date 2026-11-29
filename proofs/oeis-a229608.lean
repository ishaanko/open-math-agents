import OMAStatements.S_oeis_a229608
import Mathlib

/-!
Disproof of the conjunction of conjectures in OEIS A229608: its second part, column 1 =
A193507, fails at row 14 (as noted in the entry by Peter Munn, Jul 30 2017).

* The first terms of rows 1..14 are 2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101, 103, 109, 113.
  Each is computed as the least prime not occurring in the earlier rows: every row is strictly
  increasing, so for primes up to 113 membership in a row is decided by its terms up to the
  first one above 113, which are computed from explicit values of `nextp`.
* So T(14,1) = 113. But 113 is not in the set defining A193507(14): for the prime x = 127 >= 113,
  pi(127) - pi(63) = 31 - 18 = 13 < 14. Hence A193507(14) is not 113.
-/

namespace OMA.A229608Disproof

open OMA.S_oeis_a229608

theorem nextp_gt (p : ℕ) : 2 * p < nextp p := by
  have hne : {q : ℕ | q.Prime ∧ 2 * p < q}.Nonempty := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (2 * p + 1)
    exact ⟨q, hq2, by omega⟩
  exact (Nat.sInf_mem hne).2

theorem nextp_eq (p q : ℕ) (hq : q.Prime) (h1 : 2 * p < q)
    (h2 : ∀ r, 2 * p < r → r < q → ¬ r.Prime) : nextp p = q := by
  have hmem : q ∈ {q : ℕ | q.Prime ∧ 2 * p < q} := ⟨hq, h1⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hm := Nat.sInf_mem ⟨q, hmem⟩
  by_contra hlt
  exact h2 _ hm.2 (not_le.mp hlt) hm.1

theorem n2 : nextp 2 = 5 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n5 : nextp 5 = 11 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n11 : nextp 11 = 23 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n23 : nextp 23 = 47 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n47 : nextp 47 = 97 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n97 : nextp 97 = 197 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n3 : nextp 3 = 7 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n7 : nextp 7 = 17 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n17 : nextp 17 = 37 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n37 : nextp 37 = 79 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n79 : nextp 79 = 163 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n13 : nextp 13 = 29 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n29 : nextp 29 = 59 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n59 : nextp 59 = 127 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n19 : nextp 19 = 41 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n41 : nextp 41 = 83 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n83 : nextp 83 = 167 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n31 : nextp 31 = 67 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n67 : nextp 67 = 137 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n43 : nextp 43 = 89 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n89 : nextp 89 = 179 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n53 : nextp 53 = 107 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n107 : nextp 107 = 223 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n61 : nextp 61 = 127 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n71 : nextp 71 = 149 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n73 : nextp 73 = 149 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n101 : nextp 101 = 211 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n103 : nextp 103 = 211 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem n109 : nextp 109 = 223 :=
  nextp_eq _ _ (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)

theorem chain_strictMono (s : ℕ) : StrictMono (chain s) :=
  strictMono_nat_of_lt_succ (fun k => by
    show chain s k < nextp (chain s k)
    have := nextp_gt (chain s k)
    omega)

theorem chain_iff (s : ℕ) (l : List ℕ) (B : ℕ)
    (hl : ∀ k (h : k < l.length), chain s k = l[k]) (hB : B < chain s l.length)
    (q : ℕ) (hq : q ≤ B) : (∃ k, chain s k = q) ↔ q ∈ l := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases lt_or_ge k l.length with h | h
    · rw [hl k h]; exact List.getElem_mem h
    · exfalso
      have := (chain_strictMono s).monotone h
      omega
  · intro hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    exact ⟨k, hl k hk⟩

/-- Terms up to 113 of the rows starting at the given primes. -/
def V : ℕ → List ℕ
  | 2 => [2, 5, 11, 23, 47, 97]
  | 3 => [3, 7, 17, 37, 79]
  | 13 => [13, 29, 59]
  | 19 => [19, 41, 83]
  | 31 => [31, 67]
  | 43 => [43, 89]
  | 53 => [53, 107]
  | 61 => [61]
  | 71 => [71]
  | 73 => [73]
  | 101 => [101]
  | 103 => [103]
  | 109 => [109]
  | _ => []

/-- The first terms of rows 1..13. -/
def R : List ℕ := [2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101, 103, 109]

theorem hV (s : ℕ) (hs : s ∈ R) (q : ℕ) (hq : q ≤ 113) :
    (∃ k, chain s k = q) ↔ q ∈ V s := by
  simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · refine chain_iff _ _ 113 ?_ ?_ q hq
    · intro k hk
      simp only [V, List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp [V, chain, n2, n5, n11, n23, n47, n97, n3, n7, n17, n37, n79, n13, n29, n59, n19, n41, n83, n31, n67, n43, n89, n53, n107, n61, n71, n73, n101, n103, n109]
    · simp [V, chain, n2, n5, n11, n23, n47, n97, n3, n7, n17, n37, n79, n13, n29, n59, n19, n41, n83, n31, n67, n43, n89, n53, n107, n61, n71, n73, n101, n103, n109]

/-- The set whose infimum is the next row start after the rows starting in L. -/
def S (L : List ℕ) : Set ℕ := {q : ℕ | q.Prime ∧ ∀ s ∈ L, ∀ k, chain s k ≠ q}

theorem sInf_S (L : List ℕ) (hL : ∀ s ∈ L, s ∈ R) (v : ℕ) (hv : v ≤ 113)
    (hd : v.Prime ∧ (∀ s ∈ L, v ∉ V s) ∧ ∀ q < v, q.Prime → ∃ s ∈ L, q ∈ V s) :
    sInf (S L) = v := by
  have mem : ∀ q ≤ 113, q ∈ S L ↔ q.Prime ∧ ∀ s ∈ L, q ∉ V s := by
    intro q hq
    simp only [S, Set.mem_setOf_eq]
    refine and_congr_right (fun _ => forall₂_congr (fun s hs => ?_))
    rw [← hV s (hL s hs) q hq]
    simp
  have hvS : v ∈ S L := (mem v hv).2 ⟨hd.1, hd.2.1⟩
  apply le_antisymm (Nat.sInf_le hvS)
  have hm := Nat.sInf_mem ⟨v, hvS⟩
  by_contra hlt
  have hlt' : sInf (S L) < v := not_le.mp hlt
  obtain ⟨hp, hn⟩ := (mem _ (by omega)).1 hm
  obtain ⟨s, hs, hq⟩ := hd.2.2 _ hlt' hp
  exact hn s hs hq

theorem st (m : ℕ) (L : List ℕ) (h : starts m = L) (hL : ∀ s ∈ L, s ∈ R) (v : ℕ)
    (hv : v ≤ 113)
    (hd : v.Prime ∧ (∀ s ∈ L, v ∉ V s) ∧ ∀ q < v, q.Prime → ∃ s ∈ L, q ∈ V s) :
    starts (m + 1) = L ++ [v] := by
  rw [starts, h]
  exact congrArg (fun x => L ++ [x]) (sInf_S L hL v hv hd)

theorem h0 : starts 0 = [] := rfl

theorem h1 : starts 1 = [2] :=
  st 0 [] h0 (by decide) 2 (by norm_num) (by decide +kernel)

theorem h2 : starts 2 = [2, 3] :=
  st 1 [2] h1 (by decide) 3 (by norm_num) (by decide +kernel)

theorem h3 : starts 3 = [2, 3, 13] :=
  st 2 [2, 3] h2 (by decide) 13 (by norm_num) (by decide +kernel)

theorem h4 : starts 4 = [2, 3, 13, 19] :=
  st 3 [2, 3, 13] h3 (by decide) 19 (by norm_num) (by decide +kernel)

theorem h5 : starts 5 = [2, 3, 13, 19, 31] :=
  st 4 [2, 3, 13, 19] h4 (by decide) 31 (by norm_num) (by decide +kernel)

theorem h6 : starts 6 = [2, 3, 13, 19, 31, 43] :=
  st 5 [2, 3, 13, 19, 31] h5 (by decide) 43 (by norm_num) (by decide +kernel)

theorem h7 : starts 7 = [2, 3, 13, 19, 31, 43, 53] :=
  st 6 [2, 3, 13, 19, 31, 43] h6 (by decide) 53 (by norm_num) (by decide +kernel)

theorem h8 : starts 8 = [2, 3, 13, 19, 31, 43, 53, 61] :=
  st 7 [2, 3, 13, 19, 31, 43, 53] h7 (by decide) 61 (by norm_num) (by decide +kernel)

theorem h9 : starts 9 = [2, 3, 13, 19, 31, 43, 53, 61, 71] :=
  st 8 [2, 3, 13, 19, 31, 43, 53, 61] h8 (by decide) 71 (by norm_num) (by decide +kernel)

theorem h10 : starts 10 = [2, 3, 13, 19, 31, 43, 53, 61, 71, 73] :=
  st 9 [2, 3, 13, 19, 31, 43, 53, 61, 71] h9 (by decide) 73 (by norm_num) (by decide +kernel)

theorem h11 : starts 11 = [2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101] :=
  st 10 [2, 3, 13, 19, 31, 43, 53, 61, 71, 73] h10 (by decide) 101 (by norm_num) (by decide +kernel)

theorem h12 : starts 12 = [2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101, 103] :=
  st 11 [2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101] h11 (by decide) 103 (by norm_num) (by decide +kernel)

theorem h13 : starts 13 = [2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101, 103, 109] :=
  st 12 [2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101, 103] h12 (by decide) 109 (by norm_num) (by decide +kernel)

theorem h14 : starts 14 = [2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101, 103, 109, 113] :=
  st 13 [2, 3, 13, 19, 31, 43, 53, 61, 71, 73, 101, 103, 109] h13 (by decide) 113 (by norm_num) (by decide +kernel)

theorem T14 : T 14 1 = 113 := by
  rw [T, h14]
  rfl

theorem A14 : A193507 14 ≠ 113 := by
  intro h
  unfold A193507 at h
  have hne : {p : ℕ | p.Prime ∧ ∀ x : ℕ, x.Prime → p ≤ x →
      14 ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.sInf_empty] at h
    omega
  have hm := Nat.sInf_mem hne
  rw [h] at hm
  have h127 := hm.2 127 (by norm_num) (by norm_num)
  have pc : Nat.primeCounting 127 - Nat.primeCounting (127 / 2) = 13 := by decide +kernel
  omega

/-- Control: the first ten terms of the data, 2,5,3,11,7,13,23,17,29,19 (by antidiagonals). -/
theorem control : [T 1 1, T 1 2, T 2 1, T 1 3, T 2 2, T 3 1, T 1 4, T 2 3, T 3 2, T 4 1] =
    [2, 5, 3, 11, 7, 13, 23, 17, 29, 19] := by
  simp [T, h1, h2, h3, h4, chain, n2, n5, n11, n3, n7, n13]

end OMA.A229608Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a229608.main) := by
  intro h
  have := h.2.1 14 (by norm_num)
  rw [OMA.A229608Disproof.T14] at this
  exact OMA.A229608Disproof.A14 this.symm
