import OMAStatements.S_oeis_a116861
import Mathlib

/-!
Proof of the A116861 claim, following the argument in the entry.

Combinatorics: a partition whose distinct parts sum to 1 is all ones, so T(n,1) = 1;
distinct parts summing to 2 means all parts are 2, so T(n,2) = 0 for odd n; distinct parts
summing to 3 means the part set is {3} (one partition when 3 | n) or {1,2} (one partition for
each number b of 2's with 1 <= b <= (n-1)/2). So T(n,3) = [3 | n] + (n-1)/2 = A137719(n-2).

Matrix: the block B m is lower unitriangular, so it is invertible with lower triangular inverse
C. Row i+2 of C * B = 1 (1-based) gives C[i+2][i] = -b[i+2][i] + b[i+2][i+1] b[i+1][i]
= -T(i+2,3) + T(i+2,2) T(i+1,2), and the product vanishes because one of i+1, i+2 is odd.
-/

namespace OMA.A116861Proof

open OMA.S_oeis_a116861

lemma fs_sub {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinset ∈ (Finset.Icc 1 (p.parts.toFinset.sum id)).powerset := by
  rw [Finset.mem_powerset]
  intro x hx
  have h1 := p.parts_pos (Multiset.mem_toFinset.mp hx)
  have h2 : x ≤ p.parts.toFinset.sum id :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
  simp only [Finset.mem_Icc]
  exact ⟨h1, h2⟩

lemma fs_sub' {n k : ℕ} (p : Nat.Partition n) (h : p.parts.toFinset.sum id = k) :
    p.parts.toFinset ∈ (Finset.Icc 1 k).powerset := by
  have := fs_sub p
  rwa [h] at this

lemma enum1 : ∀ S ∈ (Finset.Icc 1 1).powerset, S.sum id = 1 → S = {1} := by decide

lemma enum2 : ∀ S ∈ (Finset.Icc 1 2).powerset, S.sum id = 2 → S = {2} := by decide

lemma enum3 : ∀ S ∈ (Finset.Icc 1 3).powerset, S.sum id = 3 → S = {3} ∨ S = {1, 2} := by
  decide

lemma eq_rep {n a : ℕ} (p : Nat.Partition n) (h : p.parts.toFinset = {a}) :
    p.parts = Multiset.replicate (Multiset.card p.parts) a ∧ n = Multiset.card p.parts * a := by
  have hr : p.parts = Multiset.replicate (Multiset.card p.parts) a := by
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun b hb => ?_⟩
    have : b ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr hb
    rw [h] at this
    simpa using this
  refine ⟨hr, ?_⟩
  have hs := p.parts_sum
  rw [hr, Multiset.sum_replicate, smul_eq_mul] at hs
  exact hs.symm

/-- The partition of n into n/a parts equal to a, when a divides n. -/
def rep (n a : ℕ) (ha : 0 < a) (hd : a ∣ n) : Nat.Partition n where
  parts := Multiset.replicate (n / a) a
  parts_pos := by
    intro i hi
    rw [Multiset.eq_of_mem_replicate hi]
    exact ha
  parts_sum := by
    rw [Multiset.sum_replicate, smul_eq_mul]
    exact Nat.div_mul_cancel hd

lemma toFinset_rep (n a : ℕ) (ha : 0 < a) (hd : a ∣ n) (hn : 0 < n) :
    (rep n a ha hd).parts.toFinset = {a} := by
  have : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn hd) ha
  ext x
  simp only [rep, Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
  omega

/-- Partitions with a single distinct part a: one if a | n, none otherwise. -/
lemma card_single (n a : ℕ) (ha : 0 < a) (hn : 0 < n) :
    ((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => p.parts.toFinset = {a})).card = if a ∣ n then 1 else 0 := by
  split_ifs with hd
  · rw [Finset.card_eq_one]
    refine ⟨rep n a ha hd, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hq
      obtain ⟨h1, h2⟩ := eq_rep q hq
      apply Nat.Partition.ext
      rw [h1]
      show Multiset.replicate (Multiset.card q.parts) a = Multiset.replicate (n / a) a
      rw [Nat.div_eq_of_eq_mul_left ha h2]
    · rintro rfl
      exact toFinset_rep n a ha hd hn
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hq
    obtain ⟨_, h2⟩ := eq_rep q hq
    exact hd ⟨_, by rw [h2, mul_comm]⟩

lemma T_one (n : ℕ) (hn : 0 < n) : T n 1 = 1 := by
  have h := card_single n 1 Nat.one_pos hn
  rw [if_pos (one_dvd n)] at h
  have e : (Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => p.parts.toFinset.sum id = 1) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.toFinset = {1}) := by
    apply Finset.filter_congr
    intro q _
    constructor
    · intro hq
      exact enum1 _ (fs_sub' q hq) hq
    · intro hq
      rw [hq]
      simp
  rw [T, e, h]

lemma T_two_odd (n : ℕ) (hn : n % 2 = 1) : T n 2 = 0 := by
  rw [T, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _ hq
  have h2 := enum2 _ (fs_sub' q hq) hq
  obtain ⟨_, h3⟩ := eq_rep q h2
  omega

lemma parts12 {n : ℕ} (p : Nat.Partition n) (h : p.parts.toFinset = {1, 2}) :
    p.parts = Multiset.replicate (p.parts.count 1) 1 + Multiset.replicate (p.parts.count 2) 2 := by
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : x = 1
  · subst h1; simp
  · by_cases h2 : x = 2
    · subst h2; simp
    · have : x ∉ p.parts := by
        intro hx
        have := Multiset.mem_toFinset.mpr hx
        rw [h] at this
        simp at this
        omega
      rw [Multiset.count_eq_zero.mpr this]
      simp [Ne.symm h1, Ne.symm h2]

/-- The partition 1^(n-2b) 2^b of n. -/
def mk12 (n b : ℕ) (hb : 2 * b ≤ n) : Nat.Partition n where
  parts := Multiset.replicate (n - 2 * b) 1 + Multiset.replicate b 2
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · rw [Multiset.eq_of_mem_replicate hi]; omega
    · rw [Multiset.eq_of_mem_replicate hi]; omega
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
      smul_eq_mul]
    omega

lemma card12 (n : ℕ) :
    ((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => p.parts.toFinset = {1, 2})).card = (n - 1) / 2 := by
  have key : ∀ q : Nat.Partition n, q.parts.toFinset = {1, 2} →
      1 ≤ q.parts.count 1 ∧ 1 ≤ q.parts.count 2 ∧ n = q.parts.count 1 + 2 * q.parts.count 2 := by
    intro q hq
    have hc1 : 1 ∈ q.parts := by
      rw [← Multiset.mem_toFinset, hq]; simp
    have hc2 : 2 ∈ q.parts := by
      rw [← Multiset.mem_toFinset, hq]; simp
    have hs := q.parts_sum
    rw [parts12 q hq, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      smul_eq_mul, smul_eq_mul] at hs
    refine ⟨Multiset.count_pos.mpr hc1, Multiset.count_pos.mpr hc2, ?_⟩
    omega
  rw [show (n - 1) / 2 = (Finset.Icc 1 ((n - 1) / 2)).card by simp]
  apply Finset.card_bij (fun q _ => q.parts.count 2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨h1, h2, h3⟩ := key q hq
    simp only [Finset.mem_Icc]
    omega
  · intro q hq q' hq' he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
    obtain ⟨_, _, h3⟩ := key q hq
    obtain ⟨_, _, h3'⟩ := key q' hq'
    apply Nat.Partition.ext
    rw [parts12 q hq, parts12 q' hq']
    have : q.parts.count 1 = q'.parts.count 1 := by omega
    rw [this, he]
  · intro b hb
    simp only [Finset.mem_Icc] at hb
    have hb2 : 2 * b ≤ n := by omega
    refine ⟨mk12 n b hb2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext x
      simp only [mk12, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate,
        Finset.mem_insert, Finset.mem_singleton]
      omega
    · simp [mk12, Multiset.count_replicate]

lemma T_three (n : ℕ) (hn : 0 < n) : T n 3 = (if 3 ∣ n then 1 else 0) + (n - 1) / 2 := by
  rw [← card_single n 3 (by norm_num) hn, ← card12 n, T, ← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro q _
    constructor
    · intro hq
      exact enum3 _ (fs_sub' q hq) hq
    · rintro (hq | hq) <;> rw [hq] <;> simp
  · rw [Finset.disjoint_filter]
    intro q _ h1 h2
    rw [h1] at h2
    have : (2 : ℕ) ∈ ({3} : Finset ℕ) := by rw [h2]; simp
    simp at this

lemma A_formula : ∀ i : ℕ, A137719 i = ((if 3 ∣ i + 2 then 1 else 0) + (i + 1) / 2 : ℕ) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | 5, _ => decide
    | j + 6, ih =>
      rw [A137719, ih j (by omega)]
      have e1 : (3 ∣ j + 6 + 2) ↔ (3 ∣ j + 2) := by omega
      have e2 : (j + 6 + 1) / 2 = (j + 1) / 2 + 3 := by omega
      rw [e2]
      by_cases h : 3 ∣ j + 2
      · rw [if_pos h, if_pos (e1.mpr h)]; push_cast; ring
      · rw [if_neg h, if_neg (fun h' => h (e1.mp h'))]; push_cast; ring

lemma sum3 {m : ℕ} (f : Fin m → ℤ) (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) : ∑ x, f x = f a + f b + f c := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c})]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    ring
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h x hx.1 hx.2.1 hx.2.2

lemma B_low (m : ℕ) : (B m).IsLowerTriangular := by
  intro r s h
  have : r.val < s.val := h
  simp only [B]
  rw [if_neg (by omega)]

lemma B_diag (m : ℕ) (r : Fin m) : B m r r = 1 := by
  simp only [B, le_refl, if_true]
  rw [show r.val + 1 - r.val = 1 by omega, T_one _ (by omega)]
  rfl

theorem main_proof : type_of% @OMA.S_oeis_a116861.main := by
  intro m i h hi
  set M := B m with hMdef
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M (B_low m)]
    simp [hMdef, B_diag]
  have hu : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have := M.invertibleOfIsUnitDet hu
  have hC : (M⁻¹).IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular (B_low m)
  have hCM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  set C := M⁻¹ with hCdef
  let r : Fin m := ⟨i + 1, by omega⟩
  let s1 : Fin m := ⟨i, by omega⟩
  let s0 : Fin m := ⟨i - 1, by omega⟩
  have Clow : ∀ x : Fin m, r.val < x.val → C r x = 0 := fun x hx => hC hx
  have Mlow : ∀ x y : Fin m, x.val < y.val → M x y = 0 := fun x y hxy => B_low m hxy
  have Mdiag : ∀ x : Fin m, M x x = 1 := B_diag m
  -- (C * M) r r = 1
  have e0 : C r r = 1 := by
    have := congrFun (congrFun hCM r) r
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single r] at this
    · rw [Mdiag, mul_one] at this; exact this
    · intro x _ hx
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hx) with hl | hl
      · rw [Mlow x r hl, mul_zero]
      · rw [Clow x hl, zero_mul]
    · simp
  -- (C * M) r s1 = 0
  have e1 : C r s1 = - M r s1 := by
    have := congrFun (congrFun hCM r) s1
    rw [Matrix.mul_apply, Matrix.one_apply_ne (by simp [r, s1, Fin.ext_iff]),
      Fintype.sum_eq_add s1 r (by simp [r, s1, Fin.ext_iff])] at this
    · rw [Mdiag, e0] at this; linarith
    · intro x hx
      have h1 : x.val ≠ i := fun e => hx.1 (Fin.ext e)
      have h2 : x.val ≠ i + 1 := fun e => hx.2 (Fin.ext e)
      rcases lt_or_gt_of_ne h1 with hl | hl
      · rw [Mlow x s1 hl, mul_zero]
      · rw [Clow x (by show i + 1 < x.val; omega), zero_mul]
  -- (C * M) r s0 = 0
  have e2 : C r s0 + C r s1 * M s1 s0 + C r r * M r s0 = 0 := by
    have := congrFun (congrFun hCM r) s0
    rw [Matrix.mul_apply, Matrix.one_apply_ne (by simp [r, s0, Fin.ext_iff]; omega),
      sum3 _ s0 s1 r (by simp [s0, s1, Fin.ext_iff]; omega)
        (by simp [s0, r, Fin.ext_iff]) (by simp [s1, r, Fin.ext_iff])] at this
    · rw [Mdiag] at this; linarith
    · intro x hx0 hx1 hx2
      have h0 : x.val ≠ i - 1 := fun e => hx0 (Fin.ext e)
      have h1 : x.val ≠ i := fun e => hx1 (Fin.ext e)
      have h2 : x.val ≠ i + 1 := fun e => hx2 (Fin.ext e)
      by_cases hl : x.val < i - 1
      · rw [Mlow x s0 hl, mul_zero]
      · rw [Clow x (by show i + 1 < x.val; omega), zero_mul]
  have vrs1 : M r s1 = (T (i + 2) 2 : ℤ) := by
    simp only [hMdef, B, r, s1]
    rw [if_pos (by omega), show i + 1 + 1 - i = 2 by omega]
  have vs1s0 : M s1 s0 = (T (i + 1) 2 : ℤ) := by
    simp only [hMdef, B, s1, s0]
    rw [if_pos (by omega), show i + 1 - (i - 1) = 2 by omega]
  have vrs0 : M r s0 = (T (i + 2) 3 : ℤ) := by
    simp only [hMdef, B, r, s0]
    rw [if_pos (by omega), show i + 1 + 1 - (i - 1) = 3 by omega]
  have hprod : (T (i + 2) 2 : ℤ) * (T (i + 1) 2 : ℤ) = 0 := by
    rcases Nat.even_or_odd i with he | ho
    · rw [T_two_odd (i + 1) (by rcases he with ⟨k, hk⟩; omega)]; simp
    · rw [T_two_odd (i + 2) (by rcases ho with ⟨k, hk⟩; omega)]; simp
  have goal : C r s0 = -(T (i + 2) 3 : ℤ) := by
    rw [e1, e0, vrs1, vs1s0, vrs0, one_mul] at e2
    linarith
  show C r s0 = -A137719 i
  rw [goal, A_formula, T_three (i + 2) (by omega)]
  congr 2

end OMA.A116861Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a116861.main := OMA.A116861Proof.main_proof
