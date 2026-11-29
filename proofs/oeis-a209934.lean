import OMAStatements.S_oeis_a209934
import Mathlib

/-!
Proof of the A209934 conjecture: every b_n is eventually constant, from k = n on.

Below 3^(j+1) the (j+1)-almost primes are exactly the doubles of the j-almost primes,
since an odd number with j+1 prime factors is at least 3^(j+1). Once 4 p_k(n) <= 3^(k+1),
which holds at k = n because p_n(n) <= 2 * 3^(n-1), we get p_(k+1)(n) = 2 p_k(n), the
inequality propagates, and counting below 4 p_k(n)^2 among 2k+2-almost primes equals
counting below p_k(n)^2 among 2k-almost primes, so b_n(k+1) = b_n(k).
-/

namespace OMA.A209934Proof

open OMA.S_oeis_a209934

theorem len_mul {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (a * c).primeFactorsList.length = a.primeFactorsList.length + c.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hc).length_eq, List.length_append]

theorem len_prime_pow {q : ℕ} (hq : q.Prime) (i : ℕ) : (q ^ i).primeFactorsList.length = i := by
  rw [hq.primeFactorsList_pow, List.length_replicate]

theorem len_two_mul {m : ℕ} (hm : m ≠ 0) :
    (2 * m).primeFactorsList.length = m.primeFactorsList.length + 1 := by
  rw [len_mul (by norm_num) hm, Nat.primeFactorsList_prime Nat.prime_two]
  simp [add_comm]

theorem three_pow_le {m : ℕ} (hm : Odd m) : 3 ^ m.primeFactorsList.length ≤ m := by
  have h0 : m ≠ 0 := by rintro rfl; simp at hm
  have key : ∀ x ∈ m.primeFactorsList, 3 ≤ x := by
    intro x hx
    have hp := Nat.prime_of_mem_primeFactorsList hx
    have hd := Nat.dvd_of_mem_primeFactorsList hx
    have h2 : x ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
    have := hp.two_le
    omega
  calc 3 ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod := List.pow_card_le_prod _ _ key
    _ = m := Nat.prod_primeFactorsList h0

/-- Below `3^(j+1)`, the (j+1)-almost primes are exactly the doubles of the j-almost primes. -/
theorem count_double (j : ℕ) (hj : 1 ≤ j) :
    ∀ x : ℕ, 2 * x ≤ 3 ^ (j + 1) →
      Nat.count (fun m => m.primeFactorsList.length = j + 1) (2 * x)
        = Nat.count (fun m => m.primeFactorsList.length = j) x := by
  intro x
  induction x with
  | zero => intro _; simp
  | succ x ih =>
    intro hx
    rw [show 2 * (x + 1) = 2 * x + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      ih (by omega)]
    have hodd : ¬ (2 * x + 1).primeFactorsList.length = j + 1 := by
      intro h
      have := three_pow_le (m := 2 * x + 1) ⟨x, rfl⟩
      rw [h] at this
      omega
    have heven : (2 * x).primeFactorsList.length = j + 1 ↔ x.primeFactorsList.length = j := by
      rcases Nat.eq_zero_or_pos x with rfl | hx0
      · simp; omega
      · rw [len_two_mul (by omega)]; omega
    by_cases h : x.primeFactorsList.length = j
    · simp [h, heven.mpr h, hodd]
    · simp [h, mt heven.mp h, hodd]

theorem infinite_almost (k : ℕ) (hk : 1 ≤ k) :
    {m : ℕ | m.primeFactorsList.length = k}.Infinite := by
  have hinj : Set.InjOn (fun q => 2 ^ (k - 1) * q) {q : ℕ | q.Prime} := by
    intro a _ c _ h
    simpa [Nat.pos_iff_ne_zero] using h
  refine Set.Infinite.mono ?_ (Nat.infinite_setOfPred_prime.image hinj)
  rintro _ ⟨q, hq, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [len_mul (by positivity) hq.ne_zero, len_prime_pow Nat.prime_two,
    Nat.primeFactorsList_prime hq]
  simp
  omega

theorem pos_of_len {m k : ℕ} (hk : 1 ≤ k) (h : m.primeFactorsList.length = k) : m ≠ 0 := by
  rintro rfl
  simp at h
  omega

/-- The doubling step. -/
theorem p_succ (k n : ℕ) (hk : 1 ≤ k) (h : 2 * p k n ≤ 3 ^ (k + 1)) : p (k + 1) n = 2 * p k n := by
  set m := p k n with hm
  have hinf := infinite_almost k hk
  have hmem : m.primeFactorsList.length = k := Nat.nth_mem_of_infinite hinf (n - 1)
  have hcnt : Nat.count (fun m => m.primeFactorsList.length = k) m = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have h2 : (2 * m).primeFactorsList.length = k + 1 := by
    rw [len_two_mul (pos_of_len hk hmem), hmem]
  have hc2 := count_double k hk m h
  rw [hcnt] at hc2
  unfold p
  rw [← hc2]
  exact Nat.nth_count (p := fun m => m.primeFactorsList.length = k + 1) h2

theorem b_succ (k n : ℕ) (hk : 1 ≤ k) (h : 4 * p k n ≤ 3 ^ (k + 1)) :
    b n (k + 1) = b n k := by
  have hp := p_succ k n hk (by omega)
  unfold b
  rw [hp]
  set m := p k n
  have e1 : (2 * m) ^ 2 = 2 * (2 * m ^ 2) := by ring
  have e2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  have hsq : 16 * m ^ 2 ≤ 3 ^ (2 * k + 2) := by
    have := Nat.mul_le_mul h h
    calc 16 * m ^ 2 = (4 * m) * (4 * m) := by ring
      _ ≤ 3 ^ (k + 1) * 3 ^ (k + 1) := this
      _ = 3 ^ (2 * k + 2) := by ring
  have h3 : 3 ^ (2 * k + 2) = 3 * 3 ^ (2 * k + 1) := by ring
  rw [e1, e2, count_double (2 * k + 1) (by omega) _ (by omega),
    count_double (2 * k) (by omega) _ (by omega)]

/-- At k = n the n-th n-almost prime is at most 2 * 3^(n-1). -/
theorem p_bound (n : ℕ) (hn : 1 ≤ n) : p n n ≤ 2 * 3 ^ (n - 1) := by
  set P := fun m : ℕ => m.primeFactorsList.length = n
  let g : ℕ → ℕ := fun j => 2 ^ (n - j) * 3 ^ j
  have hg : ∀ j < n, P (g j) := by
    intro j hj
    show (2 ^ (n - j) * 3 ^ j).primeFactorsList.length = n
    rw [len_mul (by positivity) (by positivity), len_prime_pow Nat.prime_two,
      len_prime_pow Nat.prime_three]
    omega
  have hgle : ∀ j < n, g j ≤ 2 * 3 ^ (n - 1) := by
    intro j hj
    show 2 ^ (n - j) * 3 ^ j ≤ 2 * 3 ^ (n - 1)
    obtain ⟨t, rfl⟩ : ∃ t, n = j + 1 + t := ⟨n - j - 1, by omega⟩
    have e1 : j + 1 + t - j = t + 1 := by omega
    have e2 : j + 1 + t - 1 = j + t := by omega
    rw [e1, e2, pow_succ, pow_add]
    have : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
    calc 2 ^ t * 2 * 3 ^ j = 2 * (3 ^ j * 2 ^ t) := by ring
      _ ≤ 2 * (3 ^ j * 3 ^ t) := by gcongr
  have hginj : Set.InjOn g (Finset.range n : Set ℕ) := by
    intro a ha c hc h
    have hv : padicValNat 3 (g a) = padicValNat 3 (g c) := by rw [h]
    simp only [g] at hv
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity)
      (by positivity), padicValNat.prime_pow, padicValNat.prime_pow] at hv
    have z : ∀ i, padicValNat 3 (2 ^ i) = 0 := by
      intro i
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
      omega
    rw [z, z] at hv
    omega
  have hcount : n - 1 < Nat.count P (2 * 3 ^ (n - 1) + 1) := by
    rw [Nat.count_eq_card_filter_range]
    have hsub : (Finset.range n).image g ⊆ (Finset.range (2 * 3 ^ (n - 1) + 1)).filter P := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := hgle j hj; omega, hg j hj⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hginj, Finset.card_range] at this
    refine lt_of_lt_of_le (by omega) (this.trans (le_of_eq ?_))
    congr 1
  have := Nat.nth_lt_of_lt_count hcount
  unfold p
  exact Nat.le_of_lt_succ this

theorem invariant (n : ℕ) (hn : 1 ≤ n) :
    ∀ i : ℕ, 4 * p (n + i) n ≤ 3 ^ (n + i + 1) ∧ b n (n + i) = b n n := by
  intro i
  induction i with
  | zero =>
    refine ⟨?_, rfl⟩
    have := p_bound n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, add_zero] at this ⊢
    calc 4 * p (t + 1) (t + 1) ≤ 4 * (2 * 3 ^ t) := by omega
      _ ≤ 9 * 3 ^ t := by omega
      _ = 3 ^ (t + 1 + 1) := by ring
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have hp := p_succ (n + i) n (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [show n + (i + 1) = n + i + 1 by ring, hp]
      calc 4 * (2 * p (n + i) n) = 2 * (4 * p (n + i) n) := by ring
        _ ≤ 2 * 3 ^ (n + i + 1) := by omega
        _ ≤ 3 * 3 ^ (n + i + 1) := by omega
        _ = 3 ^ (n + i + 1 + 1) := by ring
    · rw [show n + (i + 1) = n + i + 1 by ring, b_succ (n + i) n (by omega) h1, h2]

end OMA.A209934Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a209934.main := by
  intro n hn
  refine ⟨n, hn, fun k hk => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = n + i := ⟨k - n, by omega⟩
  exact (OMA.A209934Proof.invariant n hn i).2
