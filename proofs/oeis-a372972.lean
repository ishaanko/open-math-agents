import OMAStatements.S_oeis_a372972
import Mathlib

/-!
Proof of the conjecture in OEIS A372972: every k with tau(k) < A008479(k) lies in A361098,
and the inclusion is proper (k = 48).

Write r = rad k and s = k / r, so k = r * s. Sending m to m / r maps the numbers m <= k
with the same prime factors as k injectively into [1, s], so A008479(k) <= s.

* If s <= q, the smallest prime not dividing k, then every prime p <= s divides k, so
  s <= 2^pi(s) <= 2^omega(k) <= tau(k) (the first inequality from Bertrand's postulate).
  Hence a term has q < s, i.e. r * q < k; squarefree k have s = 1 and are excluded too.
* If every prime factor of k that is at most s equals one prime p and s = p^j, then the
  images m / r are powers p^i <= p^j, so A008479(k) <= j + 1, while 1, p, ..., p^(j+1)
  divide k, so tau(k) >= j + 2. This covers prime powers k = p^(j+1), and also the case
  s < A119288(k) for k not a prime power (then s is a power of the least prime factor).
-/

namespace OMA.A372972Proof

open OMA.S_oeis_a372972

/-- Number of primes at most n. -/
def pc (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter Nat.Prime).card

theorem pc_step (m : ℕ) (hm : 0 < m) : pc m + 1 ≤ pc (2 * m) := by
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m hm.ne'
  unfold pc
  have hsub : insert p ((Finset.range (m + 1)).filter Nat.Prime) ⊆
      (Finset.range (2 * m + 1)).filter Nat.Prime := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · simp [hp]; omega
    · simp at hx ⊢; exact ⟨by omega, hx.2⟩
  have hnot : p ∉ (Finset.range (m + 1)).filter Nat.Prime := by simp; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at this
  exact this

theorem pc_mono {a b : ℕ} (h : a ≤ b) : pc a ≤ pc b := by
  unfold pc
  apply Finset.card_le_card
  intro x; simp; intro h1 h2; exact ⟨by omega, h2⟩

theorem pow_pc_big : ∀ n : ℕ, 5 ≤ n → n + 1 ≤ 2 ^ pc n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hsmall : n < 10
    · interval_cases n <;> decide
    · have hm : 5 ≤ n / 2 := by omega
      have h1 := ih (n / 2) (by omega) hm
      have h2 := pc_step (n / 2) (by omega)
      have h3 : pc (2 * (n / 2)) ≤ pc n := pc_mono (by omega)
      have h4 : 2 ^ (pc (n / 2) + 1) ≤ 2 ^ pc n :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h4
      omega

theorem le_pow_pc (n : ℕ) : n ≤ 2 ^ pc n := by
  by_cases h : 5 ≤ n
  · have := pow_pc_big n h; omega
  · interval_cases n <;> decide

theorem rad_dvd (k : ℕ) : rad k ∣ k := Nat.prod_primeFactors_dvd k

theorem rad_pos (k : ℕ) : 0 < rad k :=
  Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem k_eq (k : ℕ) : k = rad k * A003557 k := (Nat.mul_div_cancel' (rad_dvd k)).symm

theorem s_pos {k : ℕ} (hk : 0 < k) : 0 < A003557 k := by
  have := k_eq k
  rcases Nat.eq_zero_or_pos (A003557 k) with h | h
  · rw [h] at this; omega
  · exact h

theorem s_dvd (k : ℕ) : A003557 k ∣ k := ⟨rad k, by rw [mul_comm]; exact k_eq k⟩

/-- For m counted by A008479(k): rad k divides m, m / rad k is positive and divides m. -/
theorem mem_facts {k m : ℕ} (hm : m ∈ (Finset.Icc 1 k).filter
    (fun m => m.primeFactors = k.primeFactors)) :
    1 ≤ m ∧ m ≤ k ∧ rad k ∣ m ∧ m.primeFactors = k.primeFactors := by
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  refine ⟨hm.1.1, hm.1.2, ?_, hm.2⟩
  have : rad k = rad m := by unfold rad; rw [hm.2]
  rw [this]; exact rad_dvd m

theorem cnt_le_s (k : ℕ) : A008479 k ≤ A003557 k := by
  unfold A008479
  have : ((Finset.Icc 1 k).filter (fun m => m.primeFactors = k.primeFactors)).card ≤
      (Finset.Icc 1 (A003557 k)).card := by
    apply Finset.card_le_card_of_injOn (fun m => m / rad k)
    · intro m hm
      obtain ⟨h1, h2, h3, -⟩ := mem_facts hm
      simp only [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · exact (Nat.le_div_iff_mul_le (rad_pos k)).2 (by
          obtain ⟨c, hc⟩ := h3; rw [hc]; rw [hc] at h1
          have : 0 < c := by rcases Nat.eq_zero_or_pos c with h | h <;> simp_all
          nlinarith)
      · exact Nat.div_le_div_right h2
    · intro a ha b hb hab
      obtain ⟨-, -, ha3, -⟩ := mem_facts ha
      obtain ⟨-, -, hb3, -⟩ := mem_facts hb
      exact (Nat.div_left_inj ha3 hb3).1 hab
  simpa using this

theorem two_pow_omega_le (k : ℕ) (hk : 0 < k) : 2 ^ k.primeFactors.card ≤ k.divisors.card := by
  rw [Nat.card_divisors hk.ne']
  apply Finset.pow_card_le_prod
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have := (hp'.1.dvd_iff_one_le_factorization hk.ne').1 hp'.2.1
  omega

/-- The prime-power case of the counting argument. -/
theorem pow_case {k p j : ℕ} (hk : 0 < k) (hp : p.Prime) (hpk : p ∣ k)
    (hs : A003557 k = p ^ j)
    (huniq : ∀ r : ℕ, r.Prime → r ∣ k → r ≤ A003557 k → r = p) :
    A008479 k < k.divisors.card := by
  have hp2 := hp.two_le
  -- count ≤ j + 1
  have hcnt : A008479 k ≤ j + 1 := by
    unfold A008479
    have : ((Finset.Icc 1 k).filter (fun m => m.primeFactors = k.primeFactors)).card ≤
        ((Finset.range (j + 1)).image (fun i => p ^ i)).card := by
      apply Finset.card_le_card_of_injOn (fun m => m / rad k)
      · intro m hm
        obtain ⟨h1, h2, h3, h4⟩ := mem_facts hm
        obtain ⟨c, hc⟩ := h3
        have hrad := rad_pos k
        have hc0 : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [h] at hc; omega
          · exact h
        have hdiv : m / rad k = c := by rw [hc]; exact Nat.mul_div_cancel_left c hrad
        have hcle : c ≤ A003557 k := by
          rw [← hdiv]; exact Nat.div_le_div_right h2
        have hcp : c = p ^ c.primeFactorsList.length := by
          apply Nat.eq_prime_pow_of_unique_prime_dvd hc0.ne'
          intro d hd hdc
          apply huniq d hd
          · have hdm : d ∣ m := hc ▸ Dvd.dvd.mul_left hdc _
            have : d ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hd, hdm, by omega⟩
            rw [h4] at this
            exact (Nat.mem_primeFactors.1 this).2.1
          · exact le_trans (Nat.le_of_dvd hc0 hdc) hcle
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
        refine ⟨c.primeFactorsList.length, ?_, ?_⟩
        · have h5 : p ^ c.primeFactorsList.length ≤ p ^ j := by rw [← hcp, ← hs]; exact hcle
          have := (Nat.pow_le_pow_iff_right (by omega)).1 h5
          omega
        · rw [hdiv]; exact hcp.symm
      · intro a ha b hb hab
        obtain ⟨-, -, ha3, -⟩ := mem_facts ha
        obtain ⟨-, -, hb3, -⟩ := mem_facts hb
        exact (Nat.div_left_inj ha3 hb3).1 hab
    exact le_trans this (Finset.card_image_le.trans (by simp))
  -- tau ≥ j + 2
  have htau : j + 2 ≤ k.divisors.card := by
    have hprad : p ∣ rad k :=
      Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpk, hk.ne'⟩)
    have hpj : p ^ (j + 1) ∣ k := by
      rw [k_eq k, hs, pow_succ, mul_comm (p ^ j) p]
      exact Nat.mul_dvd_mul_right hprad _
    have hsub : (Finset.range (j + 2)).image (fun i => p ^ i) ⊆ k.divisors := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Nat.mem_divisors]
      exact ⟨dvd_trans (Nat.pow_dvd_pow p (by omega)) hpj, hk.ne'⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective hp2)] at this
    simpa using this
  omega

theorem q_lt_s {k : ℕ} (hk : 0 < k) (hg : k.divisors.card < A008479 k) :
    A053669 k < A003557 k := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.range (A003557 k + 1)).filter Nat.Prime ⊆ k.primeFactors := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    refine Nat.mem_primeFactors.2 ⟨hp.2, ?_, hk.ne'⟩
    by_contra hpk
    have hq : A053669 k ≤ p := Nat.sInf_le ⟨hp.2, hpk⟩
    have hps : p = A003557 k := by omega
    exact hpk (hps ▸ s_dvd k)
  have h1 := cnt_le_s k
  have h2 := le_pow_pc (A003557 k)
  have h3 : 2 ^ pc (A003557 k) ≤ 2 ^ k.primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card hsub)
  have h4 := two_pow_omega_le k hk
  omega

theorem q_prime {k : ℕ} (hk : 0 < k) : (A053669 k).Prime := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (k + 1)
  have hne : ({p : ℕ | p.Prime ∧ ¬ p ∣ k} : Set ℕ).Nonempty :=
    ⟨p, hp2, fun h => by have := Nat.le_of_dvd hk h; omega⟩
  exact (Nat.sInf_mem hne).1

theorem part1 (k : ℕ) (hk : inA372972 k) : inA361098 k := by
  obtain ⟨hk0, hg⟩ := hk
  unfold g at hg
  have hg' : k.divisors.card < A008479 k := by omega
  have hq := q_lt_s hk0 hg'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- not a prime power
    rintro ⟨p, m, hp, hm, rfl⟩
    have hp' := hp.nat_prime
    have hrad : rad (p ^ m) = p := by
      unfold rad; rw [Nat.primeFactors_prime_pow hm.ne' hp', Finset.prod_singleton]
    have hs : A003557 (p ^ m) = p ^ (m - 1) := by
      unfold A003557; rw [hrad]
      have := Nat.pow_div (show 1 ≤ m from hm) hp'.pos
      rwa [pow_one] at this
    have := pow_case hk0 hp' (dvd_pow_self p hm.ne') hs (by
      intro r hr hrd _; exact (Nat.prime_dvd_prime_iff_eq hr hp').1 (hr.dvd_of_dvd_pow hrd))
    omega
  · -- not squarefree
    intro hsq
    have hrad : rad k = k := Nat.prod_primeFactors_of_squarefree hsq
    have hs : A003557 k = 1 := by
      unfold A003557; rw [hrad, Nat.div_self hk0]
    have := (q_prime hk0).two_le
    omega
  · have := k_eq k
    have hr := rad_pos k
    calc rad k * A053669 k < rad k * A003557 k := Nat.mul_lt_mul_of_pos_left hq hr
      _ = k := this.symm
  · unfold A119288
    split_ifs with hpp
    · exact s_pos hk0
    · push Not at hpp
      by_contra hlt
      push Not at hlt
      have hk1 : k ≠ 1 := by omega
      have hp : k.minFac.Prime := Nat.minFac_prime hk1
      have huniq : ∀ r : ℕ, r.Prime → r ∣ k → r ≤ A003557 k → r = k.minFac := by
        intro r hr hrk hrs
        by_contra hne
        have hlt' : k.minFac < r := lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le hrk) (Ne.symm hne)
        have : sInf {p : ℕ | p.Prime ∧ p ∣ k ∧ k.minFac < p} ≤ r := Nat.sInf_le ⟨hr, hrk, hlt'⟩
        omega
      have hspos := s_pos hk0
      have hs : A003557 k = k.minFac ^ (A003557 k).primeFactorsList.length := by
        apply Nat.eq_prime_pow_of_unique_prime_dvd hspos.ne'
        intro d hd hds
        exact huniq d hd (dvd_trans hds (s_dvd k)) (Nat.le_of_dvd hspos hds)
      have := pow_case hk0 hp (Nat.minFac_dvd k) hs huniq
      omega

theorem pf48 : Nat.primeFactors 48 = {2, 3} := by
  rw [show (48 : ℕ) = 2 ^ 4 * 3 ^ 1 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  rfl

theorem rad48 : rad 48 = 6 := by
  unfold rad; rw [pf48]; rfl

theorem q48 : A053669 48 = 5 := by
  unfold A053669
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by norm_num⟩
  · apply le_csInf (⟨5, by norm_num, by norm_num⟩ : ({p : ℕ | p.Prime ∧ ¬ p ∣ 48} : Set ℕ).Nonempty)
    rintro p ⟨hp, hpd⟩
    by_contra h
    push Not at h
    interval_cases p <;> revert hp hpd <;> decide

theorem part2 : inA361098 48 ∧ ¬ inA372972 48 := by
  have hs : A003557 48 = 8 := by unfold A003557; rw [rad48]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have := (isPrimePow_iff_card_primeFactors_eq_one).1 h
    rw [pf48] at this
    simp at this
  · intro h
    have := Nat.isUnit_iff.1 (h 2 ⟨12, by norm_num⟩)
    omega
  · rw [rad48, q48]; norm_num
  · rw [hs]
    unfold A119288
    split_ifs with h
    · norm_num
    · have : sInf {p : ℕ | p.Prime ∧ p ∣ 48 ∧ Nat.minFac 48 < p} ≤ 3 :=
        Nat.sInf_le ⟨Nat.prime_three, by norm_num, by norm_num⟩
      omega
  · rintro ⟨-, hg⟩
    unfold g at hg
    have h1 := cnt_le_s 48
    rw [hs] at h1
    have h2 : (Nat.divisors 48).card = 10 := by decide
    omega

end OMA.A372972Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372972.main :=
  ⟨OMA.A372972Proof.part1, ⟨48, OMA.A372972Proof.part2⟩⟩
