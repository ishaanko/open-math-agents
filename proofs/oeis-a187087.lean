import OMAStatements.S_oeis_a187087
import Mathlib

/-!
Proof of the A187087 claim: the odd squares 3^2, ..., 15^2 are values of Chowla's function
(witnesses 14, 46, 40, 158, 130, 190, 208), and 17^2 = 289 is not.

Suppose chowla n = 289 and let D be the set of divisors of n strictly between 1 and n.
* Every element of D is at most 289, so the sum only involves d < 290 and equals the
  bounded sum `T n 290`, which the kernel evaluates.
* If n is even then n/2 lies in D, so n ≤ 579.
* If n is odd and not a square, d ↦ n/d is a fixed-point-free involution of D whose
  elements are all odd; summing in ZMod 2 gives 289 ≡ 0 (mod 2), absurd.
* If n = m^2 with m > 1 then m lies in D, so m ≤ 289.
The finitely many remaining n are checked by `decide +kernel`.
-/

namespace OMA.A187087Proof

open OMA.S_oeis_a187087

/-- Bounded Chowla sum: the sum of the d < k with d ∣ n and 1 < d < n. Written with
`Nat.rec` (no structural-recursion wrapper) so that the kernel evaluates it cheaply. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => acc + bif (n % k == 0 && Nat.blt 1 k && Nat.blt k n) then k else 0) k

/-- `allB f m` checks `f i` for every i < m. -/
noncomputable def allB (f : ℕ → Bool) (m : ℕ) : Bool :=
  Nat.rec true (fun m acc => f m && acc) m

theorem allB_spec (f : ℕ → Bool) (m : ℕ) (h : allB f m = true) : ∀ i < m, f i = true := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    have h' : (f m && allB f m) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h'.2 i hi
    · exact h'.1

theorem T_eq (n k : ℕ) :
    T n k = ((Finset.range k).filter (fun d => d ∣ n ∧ 1 < d ∧ d < n)).sum id := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs : T n (k + 1) =
        T n k + bif (n % k == 0 && Nat.blt 1 k && Nat.blt k n) then k else 0 := rfl
    rw [hs, Finset.range_add_one, Finset.filter_insert, ih]
    have hb : (n % k == 0 && Nat.blt 1 k && Nat.blt k n) = true ↔ (k ∣ n ∧ 1 < k ∧ k < n) := by
      simp [Nat.blt_eq, Nat.dvd_iff_mod_eq_zero, and_assoc]
    by_cases h : k ∣ n ∧ 1 < k ∧ k < n
    · rw [if_pos h, Finset.sum_insert (by simp), add_comm, hb.mpr h, cond_true]
      rfl
    · rw [if_neg h, Bool.eq_false_iff.mpr (fun e => h (hb.mp e)), cond_false, add_zero]

theorem chk_even : ∀ n < 580, T n 290 ≠ 289 := by
  intro n hn
  have := allB_spec (fun n => T n 290 != 289) 580 (by decide +kernel) n hn
  simpa using this

theorem chk_sq : ∀ m < 290, m % 2 = 1 → T (m * m) 290 ≠ 289 := by
  intro m hm ho
  have := allB_spec (fun m => m % 2 == 0 || T (m * m) 290 != 289) 290 (by decide +kernel) m hm
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  omega

theorem mem_D {n d : ℕ} (hn : 0 < n) :
    d ∈ (Nat.divisors n).filter (fun d => 1 < d ∧ d < n) ↔ d ∣ n ∧ 1 < d ∧ d < n := by
  simp [Nat.mem_divisors, hn.ne']

theorem no289 (n : ℕ) (hn : 0 < n) : chowla n ≠ 289 := by
  intro hc
  set D := (Nat.divisors n).filter (fun d => 1 < d ∧ d < n) with hD
  have hsum : D.sum id = 289 := hc
  have hle : ∀ d ∈ D, d ≤ 289 := by
    intro d hd
    rw [← hsum]
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
  have hT : T n 290 = 289 := by
    rw [T_eq, ← hsum]
    congr 1
    ext d
    rw [Finset.mem_filter, Finset.mem_range, mem_D hn]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨by have := hle d ((mem_D hn).mpr h); omega, h⟩
  rcases Nat.even_or_odd n with he | ho
  · -- n even: n / 2 ∈ D, so n ≤ 579
    obtain ⟨r, hr⟩ := he
    by_cases hsmall : n < 580
    · exact chk_even n hsmall hT
    · have hmem : r ∈ D := (mem_D hn).mpr ⟨⟨2, by omega⟩, by omega, by omega⟩
      have := hle r hmem
      omega
  · by_cases hsq : ∃ m, m * m = n
    · obtain ⟨m, rfl⟩ := hsq
      have hm1 : 1 < m := by
        rcases Nat.lt_or_ge 1 m with h | h
        · exact h
        · exfalso
          obtain ⟨d, hd⟩ := Finset.nonempty_of_sum_ne_zero (f := id) (s := D) (by rw [hsum]; norm_num)
          have := (mem_D hn).mp hd
          nlinarith
      have hmem : m ∈ D := (mem_D hn).mpr ⟨⟨m, rfl⟩, hm1, by nlinarith⟩
      have := hle m hmem
      exact chk_sq m (by omega) (by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exfalso
          rcases ho with ⟨s, hs⟩
          ring_nf at hs
          omega
        · omega) hT
    · -- involution d ↦ n / d on D, all elements odd
      have hz : ∑ d ∈ D, ((d : ℕ) : ZMod 2) = 0 := by
        refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hdv, h1, h2⟩ := (mem_D hn).mp hd
          have od : Odd d := Odd.of_dvd_nat ho hdv
          have oq : Odd (n / d) := Odd.of_dvd_nat ho (Nat.div_dvd_of_dvd hdv)
          rw [(ZMod.natCast_eq_one_iff_odd).mpr od, (ZMod.natCast_eq_one_iff_odd).mpr oq]
          decide
        · intro d hd _ heq
          obtain ⟨hdv, h1, h2⟩ := (mem_D hn).mp hd
          apply hsq
          refine ⟨d, ?_⟩
          have := Nat.div_mul_cancel hdv
          rw [heq] at this
          exact this
        · intro d hd
          obtain ⟨hdv, h1, h2⟩ := (mem_D hn).mp hd
          refine (mem_D hn).mpr ⟨Nat.div_dvd_of_dvd hdv, ?_, ?_⟩
          · have hc := Nat.div_mul_cancel hdv
            by_contra hlt
            have : n / d ≤ 1 := by omega
            nlinarith
          · exact Nat.div_lt_self hn h1
        · intro d hd
          obtain ⟨hdv, h1, h2⟩ := (mem_D hn).mp hd
          exact Nat.div_div_self hdv hn.ne'
      have hcast : ((D.sum id : ℕ) : ZMod 2) = ∑ d ∈ D, ((d : ℕ) : ZMod 2) := by
        rw [Nat.cast_sum]
        rfl
      rw [hsum, hz] at hcast
      exact absurd hcast (by decide)

theorem witnesses :
    ∀ k : ℕ, Odd k → 1 < k → k < 17 → ∃ n : ℕ, 0 < n ∧ chowla n = k ^ 2 := by
  intro k hk h1 h2
  obtain ⟨j, rfl⟩ := hk
  have : j < 8 := by omega
  interval_cases j
  · omega
  · exact ⟨14, by norm_num, by decide +kernel⟩
  · exact ⟨46, by norm_num, by decide +kernel⟩
  · exact ⟨40, by norm_num, by decide +kernel⟩
  · exact ⟨158, by norm_num, by decide +kernel⟩
  · exact ⟨130, by norm_num, by decide +kernel⟩
  · exact ⟨190, by norm_num, by decide +kernel⟩
  · exact ⟨208, by norm_num, by decide +kernel⟩

end OMA.A187087Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a187087.main :=
  ⟨OMA.A187087Proof.witnesses, fun n hn => by
    simpa using OMA.A187087Proof.no289 n hn⟩
