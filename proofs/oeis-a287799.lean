import OMAStatements.S_oeis_a287799
import Mathlib

/-!
Disproof of the conjecture in OEIS A287799 that every term after a(2) = 3 is 3 times a prime.

Robert Israel (comment in the entry, Jul 14 2017) found the member
13304379 = 3 * 11 * 403163 (it is a(149)). Its eight divisors x give the eight numbers
x^2 + 2*(m/x)^2 below, each proved prime here by a Pratt (Lucas) certificate whose modular
powers are computed by a binary exponentiation `pm` that the kernel evaluates.
-/

namespace OMA.A287799Disproof

/-- Binary modular exponentiation with fuel: `pm f b e m = b ^ e % m` once `e < 2 ^ f`. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then pm f (b * b % m) (e / 2) m * b % m
    else pm f (b * b % m) (e / 2) m

theorem pm_eq : ∀ f b e m : ℕ, e < 2 ^ f → pm f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e m h
    have : e = 0 := by simpa using h
    subst this
    simp [pm]
  | succ f ih =>
    intro b e m h
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have key : pm f (b * b % m) (e / 2) m = (b * b) ^ (e / 2) % m := by
      rw [ih _ _ _ h2, ← Nat.pow_mod]
    by_cases he : e = 0
    · subst he; simp [pm]
    · by_cases ho : e % 2 = 1
      · have : e = 2 * (e / 2) + 1 := by omega
        simp only [pm, he, ho, if_false, if_true, key]
        conv_rhs => rw [this, pow_succ, pow_mul, sq]
        rw [Nat.mod_mul_mod]
      · have : e = 2 * (e / 2) := by omega
        simp only [pm, he, ho, if_false, key]
        conv_rhs => rw [this, pow_mul, sq]

/-- Lucas primality test in a form the kernel can check. -/
theorem prime_of_cert (p a : ℕ) (L : List ℕ) (h2 : 2 ≤ p) (hL : ∀ q ∈ L, Nat.Prime q)
    (hprod : L.prod = p - 1) (hlt : p < 2 ^ 64) (hfull : pm 64 a (p - 1) p = 1)
    (hpart : ∀ q ∈ L, pm 64 a ((p - 1) / q) p ≠ 1) : Nat.Prime p := by
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← pm_eq 64 a (p - 1) p (by omega), hfull,
      Nat.cast_one]
  · intro q hq hdvd h
    rw [← hprod] at hdvd
    obtain ⟨x, hx, hqx⟩ := (Nat.Prime.prime hq).dvd_prod_iff.1 hdvd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).1 hqx
    subst hqx'
    apply hpart q hx
    rw [pm_eq 64 a _ p (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    have h' : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, Nat.cast_one]; exact h
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    rw [h', h1]

theorem p201581 : Nat.Prime 201581 :=
  prime_of_cert 201581 2 [2, 2, 5, 10079] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p403163 : Nat.Prime 403163 :=
  prime_of_cert 403163 2 [2, 201581] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, p201581, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p354013001151283 : Nat.Prime 354013001151283 :=
  prime_of_cert 354013001151283 5 [2, 3, 3, 11, 11, 403163, 403163] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, p403163, p403163, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p7786117 : Nat.Prime 7786117 :=
  prime_of_cert 7786117 2 [2, 2, 3, 3, 13, 127, 131] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p19667388952853 : Nat.Prime 19667388952853 :=
  prime_of_cert 19667388952853 2 [2, 2, 373, 1693, 7786117] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, p7786117, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p39334777905707 : Nat.Prime 39334777905707 :=
  prime_of_cert 39334777905707 2 [2, 19667388952853] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, p19667388952853, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p195753197 : Nat.Prime 195753197 :=
  prime_of_cert 195753197 2 [2, 2, 677, 72287] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p2925727282363 : Nat.Prime 2925727282363 :=
  prime_of_cert 2925727282363 5 [2, 3, 47, 53, 195753197] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, p195753197, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p408433 : Nat.Prime 408433 :=
  prime_of_cert 408433 5 [2, 2, 2, 2, 3, 67, 127] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p325080810227 : Nat.Prime 325080810227 :=
  prime_of_cert 325080810227 2 [2, 167, 2383, 408433] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, p408433, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p9030022597 : Nat.Prime 9030022597 :=
  prime_of_cert 9030022597 2 [2, 2, 3, 3, 7, 109, 547, 601] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p162540406747 : Nat.Prime 162540406747 :=
  prime_of_cert 162540406747 2 [2, 3, 3, 9030022597] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, p9030022597, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p859709 : Nat.Prime 859709 :=
  prime_of_cert 859709 2 [2, 2, 197, 1091] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p1280966411 : Nat.Prime 1280966411 :=
  prime_of_cert 1280966411 6 [2, 5, 149, 859709] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, p859709, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p1462863641363 : Nat.Prime 1462863641363 :=
  prime_of_cert 1462863641363 2 [2, 571, 1280966411] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, p1280966411, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p19667388952867 : Nat.Prime 19667388952867 :=
  prime_of_cert 19667388952867 2 [2, 3, 229, 1429, 1523, 6577] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p138587 : Nat.Prime 138587 :=
  prime_of_cert 138587 2 [2, 7, 19, 521] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p1108697 : Nat.Prime 1108697 :=
  prime_of_cert 1108697 3 [2, 2, 2, 138587] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, p138587, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p783214604317 : Nat.Prime 783214604317 :=
  prime_of_cert 783214604317 2 [2, 2, 3, 3, 3, 31, 211, 1108697] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, p1108697, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem p177006500575643 : Nat.Prime 177006500575643 :=
  prime_of_cert 177006500575643 2 [2, 113, 783214604317] (by norm_num)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, p783214604317, by simp⟩)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem divs : Nat.divisors 13304379 =
    {1, 3, 11, 33, 403163, 1209489, 4434793, 13304379} := by
  rw [show (13304379 : ℕ) = 3 * 11 * 403163 by norm_num, Nat.divisors_mul, Nat.divisors_mul,
    Nat.Prime.divisors (by norm_num), Nat.Prime.divisors (by norm_num),
    Nat.Prime.divisors p403163]
  decide

theorem mem : OMA.S_oeis_a287799.InSeq 13304379 := by
  refine ⟨by norm_num, fun x y hx hy h => ?_⟩
  have hd : x ∈ Nat.divisors 13304379 := Nat.mem_divisors.2 ⟨Dvd.intro y h, by norm_num⟩
  rw [divs] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : y = 13304379 := by omega
    rw [show (1 : ℕ) ^ 2 + 2 * 13304379 ^ 2 = 354013001151283 by norm_num]
    exact p354013001151283
  · obtain rfl : y = 4434793 := by omega
    rw [show (3 : ℕ) ^ 2 + 2 * 4434793 ^ 2 = 39334777905707 by norm_num]
    exact p39334777905707
  · obtain rfl : y = 1209489 := by omega
    rw [show (11 : ℕ) ^ 2 + 2 * 1209489 ^ 2 = 2925727282363 by norm_num]
    exact p2925727282363
  · obtain rfl : y = 403163 := by omega
    rw [show (33 : ℕ) ^ 2 + 2 * 403163 ^ 2 = 325080810227 by norm_num]
    exact p325080810227
  · obtain rfl : y = 33 := by omega
    rw [show (403163 : ℕ) ^ 2 + 2 * 33 ^ 2 = 162540406747 by norm_num]
    exact p162540406747
  · obtain rfl : y = 11 := by omega
    rw [show (1209489 : ℕ) ^ 2 + 2 * 11 ^ 2 = 1462863641363 by norm_num]
    exact p1462863641363
  · obtain rfl : y = 3 := by omega
    rw [show (4434793 : ℕ) ^ 2 + 2 * 3 ^ 2 = 19667388952867 by norm_num]
    exact p19667388952867
  · obtain rfl : y = 1 := by omega
    rw [show (13304379 : ℕ) ^ 2 + 2 * 1 ^ 2 = 177006500575643 by norm_num]
    exact p177006500575643

end OMA.A287799Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287799.main) := by
  intro h
  obtain ⟨p, hp, hm⟩ := h 13304379 OMA.A287799Disproof.mem (by norm_num) (by norm_num)
  obtain rfl : p = 4434793 := by omega
  norm_num at hp
