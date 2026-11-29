import OMAStatements.S_oeis_a162634
import Mathlib

namespace A162634Proof
open Finset Filter Topology
open OMA.S_oeis_a162634

lemma tm_le (k : ℕ) : tm k ≤ 1 := by unfold tm; omega

lemma tm_even (k : ℕ) : tm (2 * k) = tm k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  · have h1 : (2 * k) % 2 = 0 := by omega
    have h2 : (2 * k) / 2 = k := by omega
    unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega), h1, h2, List.sum_cons]
    simp

lemma tm_odd (k : ℕ) : tm (2 * k + 1) = 1 - tm k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  have hl := tm_le k
  unfold tm at hl ⊢
  rw [Nat.digits_def' (by norm_num) (by omega), h1, h2, List.sum_cons]
  omega

lemma tm_flip : ∀ j k : ℕ, k < 2 ^ j → tm (2 ^ j + k) = 1 - tm k := by
  intro j
  induction j with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    decide
  | succ j ih =>
    intro k hk
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hi : i < 2 ^ j := by rw [pow_succ] at hk; omega
      have e : 2 ^ (j + 1) + 2 * i = 2 * (2 ^ j + i) := by rw [pow_succ]; ring
      rw [e, tm_even, tm_even, ih i hi]
    · have hi : i < 2 ^ j := by rw [pow_succ] at hk; omega
      have e : 2 ^ (j + 1) + (2 * i + 1) = 2 * (2 ^ j + i) + 1 := by rw [pow_succ]; ring
      rw [e, tm_odd, tm_odd, ih i hi]

/-- Partial sums of the Thue-Morse constant. -/
noncomputable def P (L : ℕ) : ℝ := ∑ k ∈ range L, (tm k : ℝ) / 2 ^ (k + 1)

lemma geom_bound (g : ℕ → ℝ) (h0 : ∀ k, 0 ≤ g k) (h1 : ∀ k, g k ≤ 1) (L : ℕ) :
    0 ≤ ∑ k ∈ range L, g k / 2 ^ (k + 1) ∧ ∑ k ∈ range L, g k / 2 ^ (k + 1) ≤ 1 - 1 / 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    have a0 := h0 L
    have a1 := h1 L
    have hp : (0 : ℝ) < 2 ^ L := by positivity
    have e : (1 : ℝ) / 2 ^ (L + 1) = (1 / 2 ^ L) / 2 := by rw [pow_succ]; field_simp
    have b1 : g L / 2 ^ (L + 1) ≤ 1 / 2 ^ (L + 1) :=
      div_le_div_of_nonneg_right a1 (by positivity)
    have b0 : 0 ≤ g L / 2 ^ (L + 1) := by positivity
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

lemma geom_exact (L : ℕ) : ∑ k ∈ range L, (1 : ℝ) / 2 ^ (k + 1) = 1 - 1 / 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    have hp : (0 : ℝ) < 2 ^ L := by positivity
    rw [pow_succ]
    field_simp
    ring

lemma P_add (L L' : ℕ) :
    P (L + L') = P L + (1 / 2 ^ L) * ∑ k ∈ range L', (tm (L + k) : ℝ) / 2 ^ (k + 1) := by
  unfold P
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl (fun k _ => ?_)
  rw [show L + k + 1 = L + (k + 1) by ring, pow_add]
  field_simp

lemma P_le (L L' : ℕ) : P L ≤ P (L + L') ∧ P (L + L') ≤ P L + 1 / 2 ^ L := by
  rw [P_add]
  have hb := geom_bound (fun k => (tm (L + k) : ℝ)) (fun k => by positivity)
    (fun k => by exact_mod_cast tm_le (L + k)) L'
  have hp : (0 : ℝ) < 1 / 2 ^ L := by positivity
  have hs : (0 : ℝ) < 1 / 2 ^ L' := by positivity
  constructor
  · have := mul_nonneg hp.le hb.1
    linarith
  · have : (1 / 2 ^ L) * ∑ k ∈ range L', (tm (L + k) : ℝ) / 2 ^ (k + 1) ≤ (1 / 2 ^ L) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hb.2]) hp.le
    linarith

lemma hsum : Summable (fun k : ℕ => (tm k : ℝ) / 2 ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_geometric_two
  have h1 : (tm k : ℝ) ≤ 1 := by exact_mod_cast tm_le k
  rw [one_div_pow]
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_le_div_iff₀ (by positivity) hp, pow_succ]
  nlinarith

lemma tau_bounds (L : ℕ) : P L ≤ tmConst ∧ tmConst ≤ P L + 1 / 2 ^ L := by
  have ht : Tendsto P atTop (𝓝 tmConst) := hsum.hasSum.tendsto_sum_nat
  constructor
  · refine ge_of_tendsto ht (eventually_atTop.2 ⟨L, fun N hN => ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact (P_le L d).1
  · refine le_of_tendsto ht (eventually_atTop.2 ⟨L, fun N hN => ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact (P_le L d).2

lemma P_double (n : ℕ) :
    P (2 ^ (n + 1)) = P (2 ^ n) + (1 / 2 ^ (2 ^ n)) * ((1 - 1 / 2 ^ (2 ^ n)) - P (2 ^ n)) := by
  rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, P_add]
  congr 2
  rw [← geom_exact (2 ^ n)]
  unfold P
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun k hk => ?_)
  rw [tm_flip n k (mem_range.1 hk)]
  have := tm_le k
  push_cast [Nat.cast_sub this]
  ring

lemma a_eq (n : ℕ) : (a n : ℝ) = 2 ^ (2 ^ n) * P (2 ^ n) + 1 := by
  induction n with
  | zero => simp [a, P, tm]
  | succ n ih =>
    simp only [a]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow)]
    rw [ih, P_double]
    have hX : (0 : ℝ) < 2 ^ (2 ^ n) := by positivity
    rw [show (2 : ℝ) ^ (2 ^ (n + 1)) = (2 ^ (2 ^ n)) ^ 2 by rw [pow_succ, pow_mul]]
    field_simp
    ring

lemma tm_small : tm 0 = 0 ∧ tm 1 = 1 ∧ tm 2 = 1 ∧ tm 3 = 0 := by decide

lemma P4 : P 4 = 3 / 8 := by
  obtain ⟨h0, h1, h2, h3⟩ := tm_small
  simp [P, sum_range_succ, h0, h1, h2, h3]
  norm_num

end A162634Proof

open A162634Proof OMA.S_oeis_a162634 in
theorem OMA.solution : type_of% @OMA.S_oeis_a162634.main := by
  intro n hn
  have hM2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hX : (4 : ℝ) ≤ 2 ^ (2 ^ n) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) hM2
  set X : ℝ := 2 ^ (2 ^ n) with hXdef
  set x := P (2 ^ n) with hx
  set p2 := P (2 ^ (n + 1)) with hp2
  have hX0 : (0 : ℝ) < X := by linarith
  have hXX : (2 : ℝ) ^ (2 ^ (n + 1)) = X ^ 2 := by rw [hXdef, pow_succ, pow_mul]
  -- bounds on p2
  have h4 : 4 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h4
  have hp2b := P_le 4 d
  rw [← hd, P4] at hp2b
  have hp2lo : 3 / 8 ≤ p2 := hp2b.1
  have hp2hi : p2 ≤ 3 / 8 + 1 / 16 := by have := hp2b.2; norm_num at this ⊢; linarith
  -- value of P(2M + 4)
  have hflip : ∀ k, k < 4 → (tm (2 ^ (n + 1) + k) : ℝ) = 1 - tm k := by
    intro k hk
    have := tm_le k
    rw [tm_flip (n + 1) k (by omega)]
    push_cast [Nat.cast_sub this]
    ring
  have hP4 : P (2 ^ (n + 1) + 4) = p2 + (1 / X ^ 2) * (9 / 16) := by
    rw [P_add, hXX]
    congr 2
    obtain ⟨h0, h1, h2, h3⟩ := tm_small
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [hflip 0 (by norm_num), hflip 1 (by norm_num), hflip 2 (by norm_num),
      hflip 3 (by norm_num)]
    simp [h0, h1, h2, h3]
    norm_num
  have htau := tau_bounds (2 ^ (n + 1) + 4)
  rw [hP4, pow_add, hXX] at htau
  -- the candidate rational
  set q : ℚ := (a n : ℚ) / ((2 : ℚ) ^ (2 ^ n) + 1) with hqdef
  have hqR : ((q : ℚ) : ℝ) = (a n : ℝ) / (X + 1) := by rw [hqdef]; push_cast; rfl
  have hPd := P_double n
  rw [← hXdef, ← hx, ← hp2] at hPd
  have han := a_eq n
  rw [← hXdef, ← hx] at han
  have hid : p2 - (a n : ℝ) / (X + 1) = -((a n : ℝ) / (X + 1)) / X ^ 2 := by
    rw [hPd, han]
    field_simp
    ring
  set r : ℝ := (a n : ℝ) / (X + 1) with hr
  -- bounds on r: r (1 - 1/X^2) = p2
  have hX2 : (16 : ℝ) ≤ X ^ 2 := by nlinarith
  have hinv : 0 < 1 / X ^ 2 ∧ 1 / X ^ 2 ≤ 1 / 16 := by
    constructor
    · positivity
    · exact one_div_le_one_div_of_le (by norm_num) hX2
  set e := 1 / X ^ 2 with he
  have hid' : p2 - r = -r * e := by rw [hid, he]; ring
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have he16 : 1 / (X ^ 2 * 2 ^ 4) = e / 16 := by rw [he]; field_simp; norm_num
  rw [he16] at htau
  have hr_lo : 3 / 8 ≤ r := by nlinarith [mul_nonneg hr0 hinv.1.le]
  have hr_hi : r ≤ 7 / 15 := by nlinarith [mul_nonneg hr0 (sub_nonneg.2 hinv.2)]
  -- tau - r = (c - r) e with c in [9/16, 10/16]
  have hlo : 0 ≤ tmConst - r := by nlinarith [mul_nonneg (sub_nonneg.2 hr_hi) hinv.1.le]
  have hhi : tmConst - r ≤ e / 4 := by nlinarith [mul_nonneg (sub_nonneg.2 hr_lo) hinv.1.le]
  -- denominator bound
  have hden : (q.den : ℝ) ≤ X + 1 := by
    have hd : ((Rat.divInt (a n : ℤ) ((2 ^ (2 ^ n) + 1 : ℕ) : ℤ)).den : ℤ) ∣
        ((2 ^ (2 ^ n) + 1 : ℕ) : ℤ) := Rat.den_dvd _ _
    have hq' : Rat.divInt (a n : ℤ) ((2 ^ (2 ^ n) + 1 : ℕ) : ℤ) = q := by
      rw [Rat.divInt_eq_div, hqdef]; push_cast; rfl
    rw [hq'] at hd
    have hle := Int.le_of_dvd (by positivity) hd
    have hle' : q.den ≤ 2 ^ (2 ^ n) + 1 := by exact_mod_cast hle
    have : ((q.den : ℕ) : ℝ) ≤ ((2 ^ (2 ^ n) + 1 : ℕ) : ℝ) := by exact_mod_cast hle'
    rw [hXdef]; push_cast at this; exact this
  have hden0 : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hclose : |tmConst - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [hqR, abs_of_nonneg hlo]
    have h1 : e / 4 < 1 / (2 * (X + 1) ^ 2) := by
      rw [he, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 1 / (2 * (X + 1) ^ 2) ≤ 1 / (2 * (q.den : ℝ) ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (q.den : ℝ) ^ 2 ≤ (X + 1) ^ 2 := pow_le_pow_left₀ hden0.le hden 2
      linarith
    linarith
  obtain ⟨k, hk⟩ := Real.exists_convs_eq_rat hclose
  exact ⟨k, by rw [hk, hqR]⟩
