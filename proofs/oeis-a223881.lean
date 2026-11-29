import OMAStatements.S_oeis_a223881
import Mathlib

/-!
Proof that every term of A223881 is prime.

Write N = prime(m-1)+1, g = gcd(N, m!) and d = N/g, the denominator of m!/N.
* Chebyshev's bound 2^n ≤ (n+1) lcm(1..n) ≤ (n+1) n^π(n) gives π(m^2 - 1) ≥ m - 1, so N ≤ m^2.
* If a prime r divides d then r^(v_r(N)) does not divide m!, hence exceeds m
  (every positive x ≤ m divides m!).
* Two distinct primes r, s dividing d give coprime divisors r^(v_r N), s^(v_s N) of N,
  both > m, so N > m^2: impossible.
* If r^2 divides d then r^(v_r(N) - 1) does not divide m!. For r > m this gives r^2 ≤ N ≤ m^2,
  impossible; for r ≤ m Legendre gives r^(m/r) | m!, so r^(m/r+2) ≤ N, and r^(m/r+2) > m^2
  once m ≥ 12. The cases 2 ≤ m ≤ 11 are computed.
So d is 1 or a prime.
-/

namespace A223881Proof

open Nat Finset

theorem sq_le_two_pow (t : ℕ) (ht : 6 ≤ t) : (t + 1) ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [h]; nlinarith

theorem sq_le_two_pow' (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [h]; nlinarith

/-- `m^2 < r^(m/r + 2)` for `2 ≤ r ≤ m` and `m ≥ 12`. -/
theorem key_ineq (m r : ℕ) (hm : 12 ≤ m) (hr : 2 ≤ r) (hrm : r ≤ m) :
    m ^ 2 < r ^ (m / r + 2) := by
  obtain ⟨t, ht⟩ : ∃ t, t = m / r := ⟨_, rfl⟩
  rw [← ht]
  have hlt : m < (t + 1) * r := by
    have h1 := Nat.div_add_mod m r
    have h2 := Nat.mod_lt m (by omega : r > 0)
    rw [← ht] at h1
    nlinarith
  have hpow : (t + 1) ^ 2 ≤ r ^ t := by
    rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with h | h | h
    · subst h
      exact sq_le_two_pow t (by omega)
    · subst h
      rcases (by omega : t = 4 ∨ t = 5 ∨ 6 ≤ t) with h4 | h4 | h4
      · rw [h4]; norm_num
      · rw [h4]; norm_num
      · exact (sq_le_two_pow t h4).trans (Nat.pow_le_pow_left (by norm_num) t)
    · have h1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
      calc (t + 1) ^ 2 ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 ^ t := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ r ^ t := Nat.pow_le_pow_left h t
  calc m ^ 2 < ((t + 1) * r) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
    _ = (t + 1) ^ 2 * r ^ 2 := by ring
    _ ≤ r ^ t * r ^ 2 := Nat.mul_le_mul_right _ hpow
    _ = r ^ (t + 2) := by ring

/-- prime(m-1) < m^2, from Chebyshev's lower bound. -/
theorem nth_prime_bound (m : ℕ) (hm : 4 ≤ m) : Nat.nth Nat.Prime (m - 2) < m ^ 2 := by
  apply Nat.nth_lt_of_lt_count
  by_contra hc
  push Not at hc
  have hX : 16 ≤ m ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = m ^ 2 := ⟨m ^ 2 - 1, by omega⟩
  have hn0 : n ≠ 0 := by omega
  have hcount : Nat.count Nat.Prime (m ^ 2) = #(primesLE n) := by
    rw [primesLE_card_eq_primeCounting, ← hn]; rfl
  have hlcm : lcmUpto n ≤ n ^ (m - 2) := by
    rw [lcmUpto_eq_prod_pow_log]
    calc ∏ p ∈ primesLE n, p ^ p.log n ≤ n ^ #(primesLE n) :=
          Finset.prod_le_pow_card _ _ _ (fun p _ => Nat.pow_log_le_self p hn0)
      _ ≤ n ^ (m - 2) := Nat.pow_le_pow_right (by omega) (hcount ▸ hc)
  have h2 := Chebyshev.two_pow_le_mul_lcmUpto n
  have e1 : 2 ^ n ≤ (m ^ 2) ^ (m - 1) := by
    calc 2 ^ n ≤ (n + 1) * lcmUpto n := h2
      _ ≤ m ^ 2 * n ^ (m - 2) := by rw [hn]; exact Nat.mul_le_mul_left _ hlcm
      _ ≤ m ^ 2 * (m ^ 2) ^ (m - 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (m ^ 2) ^ (m - 1) := by
          rw [← pow_succ']; congr 1; omega
  have e2 : (m ^ 2) ^ m ≤ 2 ^ (m ^ 2) := by
    calc (m ^ 2) ^ m ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left (sq_le_two_pow' m hm) m
      _ = 2 ^ (m ^ 2) := by rw [← pow_mul, sq]
  have e3 : (m ^ 2) ^ m = (m ^ 2) ^ (m - 1) * m ^ 2 := by
    rw [← pow_succ]; congr 1; omega
  have e4 : 2 ^ (m ^ 2) = 2 ^ n * 2 := by rw [← hn, pow_succ]
  have hpos : 0 < 2 ^ n := by positivity
  have : 2 ^ n * m ^ 2 ≤ 2 ^ n * 2 := by
    calc 2 ^ n * m ^ 2 ≤ (m ^ 2) ^ (m - 1) * m ^ 2 := Nat.mul_le_mul_right _ e1
      _ ≤ 2 ^ n * 2 := by rw [← e3, ← e4]; exact e2
  have := Nat.le_of_mul_le_mul_left this hpos
  omega

theorem gt_of_not_dvd {x m : ℕ} (hx : 0 < x) (h : ¬ x ∣ m !) : m < x := by
  by_contra hc
  push Not at hc
  exact h (Nat.dvd_factorial hx hc)

/-- The arithmetic heart: for m ≥ 12 and 0 < N ≤ m^2, N / gcd(N, m!) is 1 or prime. -/
theorem core (m N : ℕ) (hm : 12 ≤ m) (hN0 : 0 < N) (hN : N ≤ m ^ 2)
    (hd1 : N / Nat.gcd N m ! ≠ 1) : (N / Nat.gcd N m !).Prime := by
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd N m ! := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = N / g := ⟨_, rfl⟩
  rw [← hg, ← hd] at hd1 ⊢
  have hgN : g ∣ N := hg ▸ Nat.gcd_dvd_left _ _
  have hNgd : N = g * d := by rw [hd]; exact (Nat.mul_div_cancel' hgN).symm
  have hd0 : d ≠ 0 := by rintro h; rw [h, mul_zero] at hNgd; omega
  have hN' : N ≠ 0 := by omega
  by_contra hnp
  -- a prime power p^j dividing d forces p^k ∤ m! when j + k = v_p(N) + 1
  have F : ∀ p : ℕ, p.Prime → ∀ j k : ℕ, p ^ j ∣ d → k ≤ N.factorization p →
      j + k = N.factorization p + 1 → ¬ p ^ k ∣ m ! := by
    intro p hp j k hj hk hjk hmk
    have h1 : p ^ k ∣ N := (Nat.pow_dvd_pow p hk).trans (Nat.ordProj_dvd N p)
    have h2 : p ^ k ∣ g := hg ▸ Nat.dvd_gcd h1 hmk
    have h3 : p ^ (N.factorization p + 1) ∣ N := by
      rw [← hjk, pow_add, hNgd, mul_comm (p ^ j)]
      exact Nat.mul_dvd_mul h2 hj
    exact Nat.pow_succ_factorization_not_dvd hN' hp h3
  have hr : d.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d', hd'⟩ := Nat.minFac_dvd d
  have hd'1 : d' ≠ 1 := by
    rintro rfl
    rw [mul_one] at hd'
    exact hnp (hd' ▸ hr)
  have hs : d'.minFac.Prime := Nat.minFac_prime hd'1
  have hsd' : d'.minFac ∣ d' := Nat.minFac_dvd d'
  have hsd : d'.minFac ∣ d := hd' ▸ Dvd.dvd.mul_left hsd' _
  have hrd : d.minFac ∣ d := Nat.minFac_dvd d
  obtain ⟨r, hrr⟩ : ∃ r, r = d.minFac := ⟨_, rfl⟩
  obtain ⟨s, hss⟩ : ∃ s, s = d'.minFac := ⟨_, rfl⟩
  rw [← hrr] at hr hrd hd'
  rw [← hss] at hs hsd hsd'
  by_cases hrs : r = s
  · -- r^2 divides d
    rw [← hrs] at hs hsd hsd'
    have hr2 : r ^ 2 ∣ d := by
      rw [hd', sq]; exact Nat.mul_dvd_mul_left r hsd'
    have hr2N : r ^ 2 ∣ N := hr2.trans (hNgd ▸ Dvd.intro_left g rfl)
    have he : 2 ≤ N.factorization r := (hr.pow_dvd_iff_le_factorization hN').1 hr2N
    have hnd := F r hr 2 (N.factorization r - 1) hr2 (by omega) (by omega)
    have hrN : r ^ N.factorization r ≤ N := Nat.le_of_dvd hN0 (Nat.ordProj_dvd N r)
    rcases lt_or_ge m r with hmr | hmr
    · have := Nat.le_of_dvd hN0 hr2N
      nlinarith
    · have hleg : r ^ (m / r) ∣ m ! := by
        rw [hr.pow_dvd_factorial_iff (Nat.lt_succ_self (Nat.log r m))]
        have hlog : 0 < Nat.log r m := Nat.log_pos hr.one_lt hmr
        have hmem : 1 ∈ Ico 1 (Nat.log r m + 1) := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
        have := Finset.single_le_sum (f := fun i => m / r ^ i) (fun i _ => Nat.zero_le _) hmem
        simpa using this
      have hlt : m / r + 2 ≤ N.factorization r := by
        by_contra hc
        exact hnd ((Nat.pow_dvd_pow r (by omega)).trans hleg)
      have := key_ineq m r hm hr.two_le hmr
      have := Nat.pow_le_pow_right hr.pos hlt
      omega
  · -- two distinct primes
    have hR := gt_of_not_dvd (pow_pos hr.pos _) (F r hr 1 _ (by simpa using hrd) le_rfl (by omega))
    have hS := gt_of_not_dvd (pow_pos hs.pos _) (F s hs 1 _ (by simpa using hsd) le_rfl (by omega))
    have hcop : Nat.Coprime (r ^ N.factorization r) (s ^ N.factorization s) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hs).2 hrs)
    have hRS := Nat.le_of_dvd hN0
      (hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd N r) (Nat.ordProj_dvd N s))
    nlinarith

theorem den_eq (a b : ℕ) (hb : 0 < b) : ((a : ℚ) / b).den = b / Nat.gcd a b := by
  rw [div_eq_mul_inv, Rat.mul_den]
  simp [hb.ne', Int.sign_natCast_of_ne_zero hb.ne']

theorem np (m p : ℕ) (hp : p.Prime) (h : Nat.count Nat.Prime p = m - 2) :
    Nat.nth Nat.Prime (m - 2) = p := by
  rw [← h]; exact Nat.nth_count hp

end A223881Proof

open A223881Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a223881.main := by
  intro m hm hden
  have hq : OMA.S_oeis_a223881.q m =
      ((Nat.factorial m : ℕ) : ℚ) / ((Nat.nth Nat.Prime (m - 2) + 1 : ℕ) : ℚ) := by
    simp [OMA.S_oeis_a223881.q]
  rw [hq, den_eq _ _ (by omega), Nat.gcd_comm] at hden ⊢
  by_cases hm12 : 12 ≤ m
  · exact core m _ hm12 (by omega) (nth_prime_bound m (by omega)) hden
  · interval_cases m
    · rw [np 2 2 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
    · rw [np 3 3 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
    · rw [np 4 5 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
    · rw [np 5 7 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
    · rw [np 6 11 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
    · rw [np 7 13 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
    · rw [np 8 17 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
    · rw [np 9 19 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
    · rw [np 10 23 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
    · rw [np 11 29 (by norm_num) (by decide)] at hden ⊢; revert hden; decide
