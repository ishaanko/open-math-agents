import OMAStatements.S_oeis_a239566
import Mathlib

/-!
Proof of the conjecture in OEIS A239566: for n ≥ 2 every root z of
z^n = 1 + z + ... + z^(n-1) other than the n-bonacci constant has |z| < 1.

Suppose r = |z| ≥ 1. Multiplying by z - 1 gives z^n (2 - z) = 1, so r^n |2 - z| = 1,
and |2 - z| ≥ 2 - r. The triangle inequality gives r^n ≤ 1 + r + ... + r^(n-1), which
(times r - 1 ≥ 0) says r^n (2 - r) ≥ 1. Hence |2 - z| = 2 - r, which forces z = r real.
r = 1 is not a root, so r > 1 and r is a positive real root. Positive real roots are
unique (below a root y, x^n < 1 + ... + x^(n-1)), so r is the n-bonacci constant.
-/

namespace OMA.A239566Proof

open OMA.S_oeis_a239566

theorem below_root {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y ^ n = ∑ i ∈ Finset.range n, y ^ i) :
    x ^ n < ∑ i ∈ Finset.range n, x ^ i := by
  have hy0 : 0 < y := hx.trans hxy
  set t := x / y with ht
  have ht0 : 0 < t := div_pos hx hy0
  have ht1 : t < 1 := (div_lt_one hy0).2 hxy
  have hxt : x = t * y := by rw [ht]; field_simp
  have key : ∑ i ∈ Finset.range n, y ^ i * t ^ n < ∑ i ∈ Finset.range n, x ^ i := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0, by simp; omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [hxt, mul_pow, mul_comm (t ^ i)]
      apply mul_lt_mul_of_pos_left _ (pow_pos hy0 _)
      exact pow_lt_pow_right_of_lt_one₀ ht0 ht1 hi
  rw [← Finset.sum_mul, ← hy] at key
  calc x ^ n = y ^ n * t ^ n := by rw [hxt, mul_pow, mul_comm]
    _ < _ := key

theorem main' : type_of% @OMA.S_oeis_a239566.main := by
  intro n hn z hz hne
  by_contra hlt
  push Not at hlt
  set r := ‖z‖ with hr
  have hz' : z ^ n = ∑ i ∈ Finset.range n, z ^ i := sub_eq_zero.1 hz
  have h1 : z ^ n * (2 - z) = 1 := by
    have := geom_sum_mul z n
    rw [← hz'] at this
    linear_combination -this
  have h2 : r ^ n * ‖2 - z‖ = 1 := by
    rw [hr, ← norm_pow, ← norm_mul, h1, norm_one]
  have h4 : r ^ n ≤ ∑ i ∈ Finset.range n, r ^ i := by
    rw [hr, ← norm_pow, hz']
    exact (norm_sum_le _ _).trans (by simp [norm_pow])
  have hid : (r - 1) * (r ^ n - ∑ i ∈ Finset.range n, r ^ i) = r ^ n * (r - 2) + 1 := by
    have := geom_sum_mul r n
    linear_combination -this
  have h3 : 2 - r ≤ ‖2 - z‖ := by
    have := norm_sub_norm_le (2 : ℂ) z
    simpa [hr] using this
  have hA : 0 < r ^ n := pow_pos (by linarith) _
  have hprod : (r - 1) * (r ^ n - ∑ i ∈ Finset.range n, r ^ i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h5 : r ^ n * (2 - r) = 1 := by
    have : r ^ n * (2 - r) ≤ r ^ n * ‖2 - z‖ := mul_le_mul_of_nonneg_left h3 hA.le
    nlinarith
  have h6 : ‖2 - z‖ = 2 - r := by
    have : r ^ n * ‖2 - z‖ = r ^ n * (2 - r) := by rw [h2, h5]
    exact mul_left_cancel₀ hA.ne' this
  have hsq1 : ‖2 - z‖ ^ 2 = (2 - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : z.re = r := by
    rw [h6] at hsq1
    nlinarith
  have him : z.im = 0 := by
    rw [hre] at hsq2
    nlinarith
  have hzr : z = (r : ℂ) := Complex.ext (by simpa using hre) (by simpa using him)
  have hr1 : r ≠ 1 := by
    intro h
    rw [h] at hzr
    rw [hzr] at hz
    simp at hz
    have : (n : ℂ) = 1 := by linear_combination -hz
    norm_cast at this
    omega
  have hrgt : 1 < r := lt_of_le_of_ne hlt (Ne.symm hr1)
  have hroot : r ^ n = ∑ i ∈ Finset.range n, r ^ i := by
    have : (r - 1) * (r ^ n - ∑ i ∈ Finset.range n, r ^ i) = 0 := by rw [hid]; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · linarith
  have hS : {x : ℝ | 0 < x ∧ x ^ n = ∑ i ∈ Finset.range n, x ^ i} = {r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxe⟩
      rcases lt_trichotomy x r with h | h | h
      · have := below_root (by omega) hx h hroot; linarith
      · exact h
      · have := below_root (by omega) (by linarith) h hxe; linarith
    · rintro rfl; exact ⟨by linarith, hroot⟩
  apply hne
  rw [hzr, nbonacci, hS, csSup_singleton]

end OMA.A239566Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a239566.main := OMA.A239566Proof.main'
