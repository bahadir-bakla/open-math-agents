import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace BealLayers

/-!
For a positive solution, the three power terms are the squares of
the coordinates on the Pythagorean cone. Proportional cone directions
therefore imply the cross-product identities used below.
-/

private theorem prime_dvd_base_of_aligned_pair
    {a b p p' q q' ell : ℕ} (ha : 0 < a) (hp : p < p')
    (hell : Nat.Prime ell) (hdiv : ell ∣ a)
    (hcross : a ^ p' * b ^ q = a ^ p * b ^ q') : ell ∣ b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hp)
  have hexp : p' = p + (d + 1) := by omega
  have heq : a ^ (d + 1) * b ^ q = b ^ q' := by
    apply Nat.mul_left_cancel (Nat.pow_pos ha : 0 < a ^ p)
    simpa only [hexp, pow_add a p, Nat.mul_assoc] using hcross
  apply hell.dvd_of_dvd_pow (n := q')
  rw [← heq, pow_succ]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _

/-- If two layers through the same bases have proportional power
coordinates and distinct first exponents, the bases share a prime.
Changing either of the other two exponents can be treated by
permuting the coordinates. The conclusion needs only the two
cross-product identities, even in the absence of the Beal equation. -/
theorem aligned_layers_common_prime
    {a b c p p' q q' r r' : ℕ} (ha : 1 < a) (hp : p ≠ p')
    (hab : a ^ p' * b ^ q = a ^ p * b ^ q')
    (hac : a ^ p' * c ^ r = a ^ p * c ^ r') :
    ∃ ell : ℕ, Nat.Prime ell ∧ ell ∣ a ∧ ell ∣ b ∧ ell ∣ c := by
  obtain ⟨ell, hell, hdiv⟩ := Nat.exists_prime_and_dvd (ne_of_gt ha)
  have ha0 : 0 < a := Nat.lt_trans Nat.zero_lt_one ha
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · exact ⟨ell, hell, hdiv,
      prime_dvd_base_of_aligned_pair ha0 hlt hell hdiv hab,
      prime_dvd_base_of_aligned_pair ha0 hlt hell hdiv hac⟩
  · exact ⟨ell, hell, hdiv,
      prime_dvd_base_of_aligned_pair ha0 hgt hell hdiv hab.symm,
      prime_dvd_base_of_aligned_pair ha0 hgt hell hdiv hac.symm⟩

/-- For two solutions, equality of the single power ratio
    a^p / b^q is enough. Cross multiplication includes no division. -/
theorem equal_slope_layers_common_prime
    {a b c p p' q q' r r' : ℕ} (ha : 1 < a) (hp : p ≠ p')
    (h₀ : a ^ p + b ^ q = c ^ r)
    (h₁ : a ^ p' + b ^ q' = c ^ r')
    (hslope : a ^ p' * b ^ q = a ^ p * b ^ q') :
    ∃ ell : ℕ, Nat.Prime ell ∧ ell ∣ a ∧ ell ∣ b ∧ ell ∣ c := by
  apply aligned_layers_common_prime (r := r) (r' := r') ha hp hslope
  rw [← h₀, ← h₁, Nat.mul_add, Nat.mul_add, Nat.mul_comm (a ^ p') (a ^ p), hslope]

/-- Equality of three quadratic interpolation formulas forces alignment
of the first two pairs. The proof is a polynomial Gram determinant
identity, so it is valid for arbitrary integer inputs. -/
private theorem midpoint_cross_int {u₀ u₁ u₂ v₀ v₁ v₂ : ℤ}
    (hu : u₀ * u₂ = u₁ ^ 2) (hv : v₀ * v₂ = v₁ ^ 2)
    (hw : (u₀ + v₀) * (u₂ + v₂) = (u₁ + v₁) ^ 2) :
    u₁ * v₀ = u₀ * v₁ := by
  have hsq : (u₁ * v₀ - u₀ * v₁) ^ 2 = 0 := by
    linear_combination u₀ * v₀ * (hw - hu - hv) - u₀ ^ 2 * hv - v₀ ^ 2 * hu
  rw [pow_two] at hsq
  rcases mul_eq_zero.mp hsq with h | h <;> exact sub_eq_zero.mp h

private theorem midpoint_cross_nat {u₀ u₁ u₂ v₀ v₁ v₂ : ℕ}
    (hu : u₀ * u₂ = u₁ ^ 2) (hv : v₀ * v₂ = v₁ ^ 2)
    (hw : (u₀ + v₀) * (u₂ + v₂) = (u₁ + v₁) ^ 2) :
    u₁ * v₀ = u₀ * v₁ := by
  have h := midpoint_cross_int
      (u₀ := (u₀ : ℤ)) (u₁ := (u₁ : ℤ)) (u₂ := (u₂ : ℤ))
      (v₀ := (v₀ : ℤ)) (v₁ := (v₁ : ℤ)) (v₂ := (v₂ : ℤ))
      (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hw)
  exact_mod_cast h

/-- With all bases larger than one it suffices for the two exponent
triples to be distinct. Equal first exponents and equal slope would
determine the second exponent, then the layer equation fixes the third. -/
theorem distinct_equal_slope_layers_common_prime
    {a b c p p' q q' r r' : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hne : (p, q, r) ≠ (p', q', r'))
    (h₀ : a ^ p + b ^ q = c ^ r)
    (h₁ : a ^ p' + b ^ q' = c ^ r')
    (hslope : a ^ p' * b ^ q = a ^ p * b ^ q') :
    ∃ ell : ℕ, Nat.Prime ell ∧ ell ∣ a ∧ ell ∣ b ∧ ell ∣ c := by
  apply equal_slope_layers_common_prime ha _ h₀ h₁ hslope
  intro heq
  subst p'
  have hq : q = q' := (Nat.pow_right_inj hb).mp
    (Nat.mul_left_cancel (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one ha)) hslope)
  subst q'
  have hr : r = r' := (Nat.pow_right_inj hc).mp (h₀.symm.trans h₁)
  exact hne (by rw [hr])

/-- A vanishing two-by-two determinant of the first two
coordinates of the real cone normals is enough to apply the discrete
prime-divisibility theorem. The square roots need not be integers. -/
theorem parallel_cone_directions_common_prime
    {a b c p p' q q' r r' : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hne : (p, q, r) ≠ (p', q', r'))
    (h₀ : a ^ p + b ^ q = c ^ r)
    (h₁ : a ^ p' + b ^ q' = c ^ r')
    (hdir : Real.sqrt ((a ^ p' : ℕ) : ℝ) * Real.sqrt ((b ^ q : ℕ) : ℝ) =
      Real.sqrt ((a ^ p : ℕ) : ℝ) * Real.sqrt ((b ^ q' : ℕ) : ℝ)) :
    ∃ ell : ℕ, Nat.Prime ell ∧ ell ∣ a ∧ ell ∣ b ∧ ell ∣ c := by
  have sqroot (m : ℕ) : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg m)
  have sqprod (m n : ℕ) :
      (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (m : ℝ) * (n : ℝ) := by
    rw [mul_pow, sqroot, sqroot]
  have hs : ((a ^ p' : ℕ) : ℝ) * ((b ^ q : ℕ) : ℝ) =
      ((a ^ p : ℕ) : ℝ) * ((b ^ q' : ℕ) : ℝ) :=
    (sqprod _ _).symm.trans ((congrArg (fun t : ℝ => t ^ 2) hdir).trans (sqprod _ _))
  apply distinct_equal_slope_layers_common_prime ha hb hc hne h₀ h₁
  exact_mod_cast hs

/-- A base triple whose exponent signatures include an arithmetic
progression has a common prime divisor, provided the first exponent
changes along the progression and its base exceeds one. -/
theorem arithmetic_progression_layers_common_prime
    {a b c p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : ℕ} (ha : 1 < a) (hp : p₀ ≠ p₁)
    (hpMid : p₀ + p₂ = p₁ + p₁) (hqMid : q₀ + q₂ = q₁ + q₁)
    (hrMid : r₀ + r₂ = r₁ + r₁)
    (h₀ : a ^ p₀ + b ^ q₀ = c ^ r₀) (h₁ : a ^ p₁ + b ^ q₁ = c ^ r₁)
    (h₂ : a ^ p₂ + b ^ q₂ = c ^ r₂) :
    ∃ ell : ℕ, Nat.Prime ell ∧ ell ∣ a ∧ ell ∣ b ∧ ell ∣ c := by
  have mid {x i j k : ℕ} (hm : i + k = j + j) :
      x ^ i * x ^ k = (x ^ j) ^ 2 := by
    rw [← pow_add, hm, pow_add, pow_two]
  apply equal_slope_layers_common_prime ha hp h₀ h₁
  apply midpoint_cross_nat (u₂ := a ^ p₂) (v₂ := b ^ q₂) (mid hpMid) (mid hqMid)
  rw [h₀, h₁, h₂]
  exact mid hrMid

end BealLayers

namespace BealLayers

private theorem quotient_of_common_power_lifts
    {x y t n i j : ℕ} (hx : 0 < x) (hxy : x < y) (ht : 1 < t) (hn : 0 < n)
    (hxLift : x ^ n = t ^ i) (hyLift : y ^ n = t ^ j) :
    ∃ m d : ℕ, y = x * m ∧ m ^ n = t ^ (d + 1) := by
  have hij : i < j := (Nat.pow_lt_pow_iff_right ht).mp
    (hxLift ▸ hyLift ▸ Nat.pow_lt_pow_left hxy hn.ne')
  have hdvd : x ^ n ∣ y ^ n := by
    rw [hxLift, hyLift]
    exact Nat.pow_dvd_pow t hij.le
  obtain ⟨m, hm⟩ := (Nat.pow_dvd_pow_iff hn.ne').mp hdvd
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
  have hj : j = i + (d + 1) := by omega
  refine ⟨m, d, hm, Nat.mul_left_cancel (Nat.pow_pos hx : 0 < x ^ n) ?_⟩
  calc x ^ n * m ^ n = y ^ n := by rw [hm, mul_pow]
       _ = t ^ i * t ^ (d + 1) := by rw [hyLift, hj, pow_add]
       _ = x ^ n * t ^ (d + 1) := by rw [hxLift]

private theorem no_strictly_smaller_summand
    {x y z t n i j k : ℕ} (hx : 0 < x) (hxy : x < y) (hsum : x + y = z)
    (ht : 1 < t) (hn : 0 < n)
    (hxLift : x ^ n = t ^ i) (hyLift : y ^ n = t ^ j) (hzLift : z ^ n = t ^ k) :
    False := by
  obtain ⟨p, hprime, hpt⟩ := Nat.exists_prime_and_dvd ht.ne'
  have hyPos : 0 < y := by omega
  have hxz : x < z := by omega
  obtain ⟨m, d, hy, hm⟩ := quotient_of_common_power_lifts hx hxy ht hn hxLift hyLift
  obtain ⟨s, e, hz, hs⟩ := quotient_of_common_power_lifts hx hxz ht hn hxLift hzLift
  have hd {w e' : ℕ} (h : w ^ n = t ^ (e' + 1)) : p ∣ w := by
    apply hprime.dvd_of_dvd_pow (n := n)
    rw [h, pow_succ]
    exact dvd_mul_of_dvd_right hpt _
  have hdiff : 1 + m = s := by
    apply Nat.mul_left_cancel hx
    simpa only [Nat.mul_add, Nat.mul_one, ← hy, ← hz] using hsum
  have hpOne : p ∣ 1 := (Nat.dvd_add_iff_left (hd hm)).mpr (hdiff ▸ hd hs)
  exact hprime.ne_one (Nat.dvd_one.mp hpOne)

private theorem two_power_of_divides_two_power {u t : ℕ}
    (hut : u ∣ t) (ht : ∃ i : ℕ, t = 2 ^ i) : ∃ j : ℕ, u = 2 ^ j := by
  obtain ⟨i, rfl⟩ := ht
  obtain ⟨j, _, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hut
  exact ⟨j, h⟩

/-- A single additive relation among positive integer powers of one
common scale can only come from 2. The input powers of the bases
exhibiting this scale may have three different exponents. -/
theorem dyadic_of_common_integer_scale
    {a b c p q r i j k t : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hA : a ^ i = t) (hB : b ^ j = t) (hC : c ^ k = t)
    (h₀ : a ^ p + b ^ q = c ^ r) :
    a ^ p = b ^ q ∧ (∃ m : ℕ, a = 2 ^ m) ∧
      (∃ m : ℕ, b = 2 ^ m) ∧ (∃ m : ℕ, c = 2 ^ m) := by
  let n := i * j * k
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hi hj) hk
  have ht : 1 < t := by
    rw [← hA]
    simpa only [pow_zero] using (Nat.pow_lt_pow_right ha hi)
  have hx : 0 < a ^ p := Nat.pow_pos (by omega)
  have hy : 0 < b ^ q := Nat.pow_pos (by omega)
  have hxLift : (a ^ p) ^ n = t ^ (p * j * k) := by
    rw [← hA, ← pow_mul, ← pow_mul]
    dsimp [n]
    congr 1
    ring
  have hyLift : (b ^ q) ^ n = t ^ (q * i * k) := by
    rw [← hB, ← pow_mul, ← pow_mul]
    dsimp [n]
    congr 1
    ring
  have hzLift : (c ^ r) ^ n = t ^ (r * i * j) := by
    rw [← hC, ← pow_mul, ← pow_mul]
    dsimp [n]
    congr 1
    ring
  have heq : a ^ p = b ^ q := by
    rcases lt_trichotomy (a ^ p) (b ^ q) with h | h | h
    · exact (no_strictly_smaller_summand hx h h₀ ht hn hxLift hyLift hzLift).elim
    · exact h
    · exact (no_strictly_smaller_summand hy h ((Nat.add_comm _ _).trans h₀)
        ht hn hyLift hxLift hzLift).elim
  have hxz : a ^ p < c ^ r := by omega
  obtain ⟨m, d, hm, hd⟩ := quotient_of_common_power_lifts hx hxz ht hn hxLift hzLift
  have hm2 : m = 2 := by
    apply Nat.mul_left_cancel hx
    rw [← hm, ← h₀, ← heq]
    omega
  have hdt : t ∣ 2 ^ n := by
    rw [← hm2, hd]
    exact dvd_pow_self t (Nat.succ_ne_zero _)
  obtain ⟨e, _, hte⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdt
  exact ⟨heq,
    two_power_of_divides_two_power (hA ▸ dvd_pow_self a hi.ne') ⟨e, hte⟩,
    two_power_of_divides_two_power (hB ▸ dvd_pow_self b hj.ne') ⟨e, hte⟩,
    two_power_of_divides_two_power (hC ▸ dvd_pow_self c hk.ne') ⟨e, hte⟩⟩

private theorem exponent_gap_of_scale
    {a p p' t : ℕ} (ha : 1 < a) (ht : 1 < t) (h : a ^ p' = a ^ p * t) :
    ∃ d : ℕ, 0 < d ∧ a ^ d = t := by
  have hpos : 0 < a ^ p := Nat.pow_pos (by omega)
  have hp : p < p' := (Nat.pow_lt_pow_iff_right ha).mp (by
    rw [h]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left ht hpos)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hp.le
  refine ⟨d, by omega, Nat.mul_left_cancel hpos ?_⟩
  simpa only [hd, pow_add] using h

private theorem scale_of_increasing_layers
    {a b c p p' q q' r r' : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hp : p < p') (h₀ : a ^ p + b ^ q = c ^ r) (h₁ : a ^ p' + b ^ q' = c ^ r')
    (hslope : a ^ p' * b ^ q = a ^ p * b ^ q') :
    ∃ t i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ a ^ i = t ∧ b ^ j = t ∧ c ^ k = t := by
  obtain ⟨i, hi'⟩ := Nat.exists_eq_add_of_le hp.le
  have hi : 0 < i := by omega
  have ht : 1 < a ^ i := by simpa only [pow_zero] using Nat.pow_lt_pow_right ha hi
  have hₐ : a ^ p' = a ^ p * a ^ i := by rw [hi', pow_add]
  have hᵦ : b ^ q' = b ^ q * a ^ i := by
    apply Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < a) : 0 < a ^ p)
    calc a ^ p * b ^ q' = (a ^ p * a ^ i) * b ^ q := by rw [← hₐ, hslope]
         _ = a ^ p * (b ^ q * a ^ i) := by ac_rfl
  have h𝒸 : c ^ r' = c ^ r * a ^ i := by rw [← h₀, ← h₁, Nat.add_mul, hₐ, hᵦ]
  obtain ⟨j, hj, hjt⟩ := exponent_gap_of_scale hb ht hᵦ
  obtain ⟨k, hk, hkt⟩ := exponent_gap_of_scale hc ht h𝒸
  exact ⟨a ^ i, i, j, k, hi, hj, hk, rfl, hjt, hkt⟩

/-- For distinct exponent signatures at fixed bases bigger than one,
equal directions on the real Pythagorean cone force equal summands
and make each base a power of 2. The determinant condition uses
only the leg components of the two cone normals. -/
theorem parallel_cone_directions_dyadic
    {a b c p p' q q' r r' : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hne : (p, q, r) ≠ (p', q', r'))
    (h₀ : a ^ p + b ^ q = c ^ r) (h₁ : a ^ p' + b ^ q' = c ^ r')
    (hdir : Real.sqrt ((a ^ p' : ℕ) : ℝ) * Real.sqrt ((b ^ q : ℕ) : ℝ) =
      Real.sqrt ((a ^ p : ℕ) : ℝ) * Real.sqrt ((b ^ q' : ℕ) : ℝ)) :
    a ^ p = b ^ q ∧ (∃ m : ℕ, a = 2 ^ m) ∧
      (∃ m : ℕ, b = 2 ^ m) ∧ (∃ m : ℕ, c = 2 ^ m) := by
  have sqprod (m n : ℕ) :
      (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (m : ℝ) * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg n)]
  have hs : ((a ^ p' : ℕ) : ℝ) * ((b ^ q : ℕ) : ℝ) =
      ((a ^ p : ℕ) : ℝ) * ((b ^ q' : ℕ) : ℝ) :=
    (sqprod _ _).symm.trans ((congrArg (fun t : ℝ => t ^ 2) hdir).trans (sqprod _ _))
  have hslope : a ^ p' * b ^ q = a ^ p * b ^ q' := by exact_mod_cast hs
  have hp : p ≠ p' := by
    intro heq
    subst p'
    have hq : q = q' := (Nat.pow_right_inj hb).mp
      (Nat.mul_left_cancel (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one ha)) hslope)
    subst q'
    have hr : r = r' := (Nat.pow_right_inj hc).mp (h₀.symm.trans h₁)
    exact hne (by rw [hr])
  have hscale : ∃ t i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧
      a ^ i = t ∧ b ^ j = t ∧ c ^ k = t := by
    rcases lt_or_gt_of_ne hp with h | h
    · exact scale_of_increasing_layers ha hb hc h h₀ h₁ hslope
    · exact scale_of_increasing_layers ha hb hc h h₁ h₀ hslope.symm
  obtain ⟨t, i, j, k, hi, hj, hk, hA, hB, hC⟩ := hscale
  exact dyadic_of_common_integer_scale ha hb hi hj hk hA hB hC h₀

end BealLayers

namespace BealLayers

private theorem power_increment (a n d : ℕ) (ha : 0 < a) :
    a ^ n + a ^ n * (a ^ d - 1) = a ^ (n + d) := by
  have hp : 0 < a ^ d := Nat.pow_pos ha
  have hs : 1 + (a ^ d - 1) = a ^ d := by omega
  calc
    a ^ n + a ^ n * (a ^ d - 1) = a ^ n * (1 + (a ^ d - 1)) := by
      rw [Nat.mul_add, Nat.mul_one]
    _ = a ^ (n + d) := by rw [hs, Nat.pow_add]

/-- Two crossed exponent layers with the same output power cannot meet at a
coprime pair of bases when the product of the gaps is at most `p * q`. -/
theorem not_coprime_of_layer_gap {a b p q h j : ℕ}
    (ha : 1 < a) (hb : 1 < b) (_hp : 0 < p) (hq : 0 < q)
    (hh : 0 < h) (hj : 0 < j) (hgap : h * j ≤ p * q)
    (heq : a ^ (p + h) + b ^ q = a ^ p + b ^ (q + j)) :
    ¬ Nat.Coprime a b := by
  intro hab
  have hbalance : a ^ p * (a ^ h - 1) = b ^ q * (b ^ j - 1) := by
    have h₁ := power_increment a p h (by omega)
    have h₂ := power_increment b q j (by omega)
    omega
  have hc : Nat.Coprime (a ^ p) (b ^ q) := (hab.pow_left p).pow_right q
  have hd₁ : a ^ p ∣ b ^ j - 1 := by
    apply hc.dvd_of_dvd_mul_left
    rw [← hbalance]
    exact Nat.dvd_mul_right _ _
  have hd₂ : b ^ q ∣ a ^ h - 1 := by
    apply hc.symm.dvd_of_dvd_mul_left
    rw [hbalance]
    exact Nat.dvd_mul_right _ _
  have hbj : 1 < b ^ j := Nat.one_lt_pow (by omega) hb
  have hah : 1 < a ^ h := Nat.one_lt_pow (by omega) ha
  have h₁ := Nat.le_of_dvd (by omega : 0 < b ^ j - 1) hd₁
  have h₂ := Nat.le_of_dvd (by omega : 0 < a ^ h - 1) hd₂
  have hlt : a ^ (p * q) < a ^ (h * j) := calc
    a ^ (p * q) = (a ^ p) ^ q := Nat.pow_mul _ _ _
    _ < (b ^ j) ^ q := Nat.pow_lt_pow_left (by omega) (by omega)
    _ = (b ^ q) ^ j := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm j q]
    _ < (a ^ h) ^ j := Nat.pow_lt_pow_left (by omega) (by omega)
    _ = a ^ (h * j) := (Nat.pow_mul _ _ _).symm
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by omega) hgap)) hlt

private theorem dvd_pos_power {d a n : ℕ} (hd : d ∣ a) (hn : 0 < n) :
    d ∣ a ^ n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left_of_dvd hd _

/-- On the common integer points of these layers, the Beal conclusion holds.
The statement even permits positive exponents below the Beal threshold. -/
theorem common_prime_of_layer_gap {a b c p q r h j : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hp : 0 < p) (hq : 0 < q)
    (hh : 0 < h) (hj : 0 < j) (hgap : h * j ≤ p * q)
    (layer₁ : a ^ (p + h) + b ^ q = c ^ r)
    (layer₂ : a ^ p + b ^ (q + j) = c ^ r) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ a ∧ ℓ ∣ b ∧ ℓ ∣ c := by
  have hn := not_coprime_of_layer_gap ha hb hp hq hh hj hgap (layer₁.trans layer₂.symm)
  obtain ⟨ℓ, hprime, hla, hlb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  refine ⟨ℓ, hprime, hla, hlb, hprime.dvd_of_dvd_pow (n := r) ?_⟩
  rw [← layer₁]
  exact Nat.dvd_add (dvd_pos_power hla (by omega)) (dvd_pos_power hlb hq)

/-- Including the unit bases in the positive Beal domain: either unit forces
both bases to be 1, while the resulting output 2 cannot be a higher power. -/
theorem common_prime_of_positive_layer_gap {a b c p q r h j : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hr : 1 < r)
    (hh : 0 < h) (hj : 0 < j) (hgap : h * j ≤ p * q)
    (layer₁ : a ^ (p + h) + b ^ q = c ^ r)
    (layer₂ : a ^ p + b ^ (q + j) = c ^ r) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ a ∧ ℓ ∣ b ∧ ℓ ∣ c := by
  have hunit : a = 1 ↔ b = 1 := by
    constructor
    · intro hau
      by_contra hbu
      have hlt : b ^ q < b ^ (q + j) := Nat.pow_lt_pow_of_lt (by omega) (by omega)
      simp only [hau, one_pow] at layer₁ layer₂
      omega
    · intro hbu
      by_contra hau
      have hlt : a ^ p < a ^ (p + h) := Nat.pow_lt_pow_of_lt (by omega) (by omega)
      simp only [hbu, one_pow] at layer₁ layer₂
      omega
  by_cases hau : a = 1
  · have hbu := hunit.mp hau
    have hout : c ^ r = 2 := by
      simp only [hau, hbu, one_pow] at layer₁
      omega
    have hnot : ¬ (c ^ r).Prime := Nat.Prime.not_prime_pow' (by omega)
    rw [hout] at hnot
    exact False.elim (hnot Nat.prime_two)
  · have hbu : b ≠ 1 := fun heq => hau (hunit.mpr heq)
    exact common_prime_of_layer_gap (by omega) (by omega) hp hq hh hj hgap layer₁ layer₂

end BealLayers

theorem BealLayers.fourth_power_triangle_of_lt {a b c r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a < b)
    (hr : Odd r) (he : a ^ 4 + b ^ 4 = c ^ r) :
    ∃ X Y Z S : ℕ, 0 < X ∧ 0 < Y ∧ 0 < S ∧
      X ^ 2 + Y ^ 2 = Z ^ 2 ∧ X * Y = 4 * c * S ^ 2 := by
  obtain ⟨t, ht⟩ := hr
  let d := b ^ 4 - a ^ 4
  let m := a ^ 4 + b ^ 4
  let n := 2 * a ^ 2 * b ^ 2
  have hab4 : a ^ 4 < b ^ 4 := Nat.pow_lt_pow_left hab (by decide)
  have hd : 0 < d := by dsimp [d]; omega
  have hsum : a ^ 4 + d = b ^ 4 := by dsimp [d]; omega
  have hm : 0 < m := by dsimp [m]; exact Nat.add_pos_left (Nat.pow_pos ha) _
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos ha)) (Nat.pow_pos hb)
  have hpyth : d ^ 2 + n ^ 2 = m ^ 2 := by
    have hn2 : n ^ 2 = 4 * a ^ 4 * b ^ 4 := by dsimp [n]; ring
    rw [hn2]
    dsimp only [m]
    rw [← hsum]
    ring
  have hscale : m = c ^ t * c ^ t * c := by
    change a ^ 4 + b ^ 4 = _
    rw [he, show r = (t + t) + 1 by omega, pow_succ, pow_add]
  refine ⟨d ^ 2, 2 * m * n, m ^ 2 + n ^ 2, a * b * d * c ^ t,
    Nat.pow_pos hd, Nat.mul_pos (Nat.mul_pos (by decide) hm) hn,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hd) (Nat.pow_pos hc), ?_, ?_⟩
  · calc
      (d ^ 2) ^ 2 + (2 * m * n) ^ 2 = (d ^ 2) ^ 2 + 4 * m ^ 2 * n ^ 2 := by ring
      _ = (m ^ 2 + n ^ 2) ^ 2 := by rw [← hpyth]; ring
  · dsimp only [n]
    rw [hscale]
    ring

theorem BealLayers.fourth_power_triangle :
    ∀ a b c r : ℕ, 0 < a → 0 < b → 0 < c → a ≠ b → Odd r →
    a ^ 4 + b ^ 4 = c ^ r →
    ∃ X Y Z S : ℕ, 0 < X ∧ 0 < Y ∧ 0 < S ∧
      X ^ 2 + Y ^ 2 = Z ^ 2 ∧ X * Y = 4 * c * S ^ 2 := by
  intro a b c r ha hb hc hab hr he
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact BealLayers.fourth_power_triangle_of_lt ha hb hc hlt hr he
  · obtain ⟨X, Y, Z, S, h⟩ :=
      BealLayers.fourth_power_triangle_of_lt hb ha hc hgt hr ((Nat.add_comm _ _).trans he)
    exact ⟨X, Y, Z, S, h⟩

namespace BealLayers

/-- Unequal summands rule out a second aligned layer at these same bases. -/
theorem equal_signatures_of_aligned_unequal_summands
    {a b c p p' q q' r r' : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (h₀ : a ^ p + b ^ q = c ^ r) (h₁ : a ^ p' + b ^ q' = c ^ r')
    (huneq : a ^ p ≠ b ^ q)
    (hdir : Real.sqrt ((a ^ p' : ℕ) : ℝ) * Real.sqrt ((b ^ q : ℕ) : ℝ) =
      Real.sqrt ((a ^ p : ℕ) : ℝ) * Real.sqrt ((b ^ q' : ℕ) : ℝ)) :
    (p, q, r) = (p', q', r') := by
  by_contra hne
  exact huneq (parallel_cone_directions_dyadic ha hb hc hne h₀ h₁ hdir).1

/-- An integer Beal solution with all exponents at least three for
which the aligned direction has exactly one exponent signature. -/
theorem three_six_three_unique_aligned_layer :
    (3 : ℕ) ^ 3 + 6 ^ 3 = 3 ^ 5 ∧
    ∀ p q r : ℕ, 3 ^ p + 6 ^ q = (3 : ℕ) ^ r →
      Real.sqrt (((3 : ℕ) ^ p : ℕ) : ℝ) * Real.sqrt (((6 : ℕ) ^ 3 : ℕ) : ℝ) =
        Real.sqrt (((3 : ℕ) ^ 3 : ℕ) : ℝ) * Real.sqrt (((6 : ℕ) ^ q : ℕ) : ℝ) →
      (p, q, r) = (3, 3, 5) := by
  have hsol : (3 : ℕ) ^ 3 + 6 ^ 3 = 3 ^ 5 := by decide
  refine ⟨hsol, ?_⟩
  intro p q r hnew hdir
  exact (equal_signatures_of_aligned_unequal_summands (a := 3) (b := 6) (c := 3)
    (by decide) (by decide) (by decide) hsol hnew (by decide) hdir).symm

/-- Every positive rational power-term slope u/v is realized by an
integer solution in the single signature (3,4,5) with a common prime.
The formulas give an integer point on each such ray. -/
theorem every_positive_ratio_has_common_prime_lift_345
    (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    ∃ a b c k : ℕ, 0 < k ∧ a ^ 3 = k * u ∧ b ^ 4 = k * v ∧
      c ^ 5 = k * (u + v) ∧ a ^ 3 + b ^ 4 = c ^ 5 ∧
      ∃ ell : ℕ, Nat.Prime ell ∧ ell ∣ a ∧ ell ∣ b ∧ ell ∣ c := by
  let w := u + v
  let k := u ^ 20 * v ^ 15 * w ^ 24
  let a := u ^ 7 * v ^ 5 * w ^ 8
  let b := u ^ 5 * v ^ 4 * w ^ 6
  let c := u ^ 4 * v ^ 3 * w ^ 5
  have hw : 1 < w := by dsimp [w]; omega
  have hk : 0 < k := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hu) (Nat.pow_pos hv))
    (Nat.pow_pos (by omega : 0 < w))
  have ha : a ^ 3 = k * u := by dsimp [a,k]; ring
  have hb : b ^ 4 = k * v := by dsimp [b,k]; ring
  have hc : c ^ 5 = k * w := by dsimp [c,k]; ring
  obtain ⟨ell, hell, hdiv⟩ := Nat.exists_prime_and_dvd hw.ne'
  have hd (z n : ℕ) (hn : n ≠ 0) : ell ∣ z * w ^ n :=
    dvd_mul_of_dvd_right (hdiv.trans (dvd_pow_self w hn)) z
  exact ⟨a, b, c, k, hk, ha, hb, hc, by rw [ha, hb, hc, ← Nat.mul_add],
    ell, hell, hd _ 8 (by decide), hd _ 6 (by decide), hd _ 5 (by decide)⟩

end BealLayers

/-! A family on the conics for signature (3,5,11). Each conic has a positive
rational point and passes all three quadratic residue tests. Its prescribed
power-marked point lies strictly below the conic. -/

namespace BealLayers

/-- The signed local conditions hold for every divisor of a base, including
composite divisors. All three square roots are explicit. -/
theorem sum_passes_quadratic_tests (a b n : ℕ) :
    (n ∣ a → IsSquare ((b : ZMod n) * ((a + b : ℕ) : ZMod n))) ∧
    (n ∣ b → IsSquare ((a : ZMod n) * ((a + b : ℕ) : ZMod n))) ∧
    (n ∣ a + b → IsSquare (-((a : ZMod n) * (b : ZMod n)))) := by
  constructor
  · intro hd
    have ha := (ZMod.natCast_eq_zero_iff a n).mpr hd
    exact ⟨b, by simp [ha]⟩
  constructor
  · intro hd
    have hb := (ZMod.natCast_eq_zero_iff b n).mpr hd
    exact ⟨a, by simp [hb]⟩
  · intro hd
    have h : (a : ZMod n) + b = 0 := by
      simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (a + b) n).mpr hd
    have h' : (b : ZMod n) + a = 0 := by rwa [add_comm]
    have hb : (b : ZMod n) = -(a : ZMod n) := eq_neg_of_add_eq_zero_left h'
    exact ⟨a, by rw [hb]; ring⟩

theorem sum_power_gap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a ^ 3 + b ^ 5 < (a + b) ^ 11 := by
  let c := a + b
  have ha' : a ≤ c := by dsimp [c]; omega
  have hb' : b ≤ c := by dsimp [c]; omega
  have hc : 2 ≤ c := by dsimp [c]; omega
  have h1 : a ^ 3 ≤ c ^ 5 :=
    (Nat.pow_le_pow_left ha' 3).trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5))
  have h2 : b ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hb' 5
  calc
    a ^ 3 + b ^ 5 ≤ c ^ 5 + c ^ 5 := Nat.add_le_add h1 h2
    _ = c ^ 5 * 2 := by ring
    _ ≤ c ^ 5 * c := Nat.mul_le_mul_left _ hc
    _ = c ^ 6 := (pow_succ c 5).symm
    _ < c ^ 11 := Nat.pow_lt_pow_right (by omega) (by decide)

/-- On the conic aX²+bY²=c the point (1,1) is rational. At the marked
point (a/c⁵,b²/c⁵), the left side is strictly smaller than c. -/
theorem conic_boundary_3511 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    let c := a + b
    (a.Coprime c ∧ b.Coprime c) ∧
    (∀ n : ℕ,
      (n ∣ a → IsSquare ((b : ZMod n) * (c : ZMod n))) ∧
      (n ∣ b → IsSquare ((a : ZMod n) * (c : ZMod n))) ∧
      (n ∣ c → IsSquare (-((a : ZMod n) * (b : ZMod n))))) ∧
    ((a : ℚ) * 1 ^ 2 + (b : ℚ) * 1 ^ 2 = (c : ℚ)) ∧
    ((a : ℚ) * ((a : ℚ) / (c : ℚ) ^ 5) ^ 2 +
      (b : ℚ) * ((b : ℚ) ^ 2 / (c : ℚ) ^ 5) ^ 2 < (c : ℚ)) := by
  dsimp only
  refine ⟨⟨Nat.coprime_self_add_right.mpr hab, Nat.coprime_add_self_right.mpr hab.symm⟩,
    sum_passes_quadratic_tests a b, by simp, ?_⟩
  have hc : 0 < ((a + b : ℕ) : ℚ) := by positivity
  have hq : (a : ℚ) ^ 3 + (b : ℚ) ^ 5 < ((a + b : ℕ) : ℚ) ^ 11 := by
    exact_mod_cast sum_power_gap ha hb
  calc
    (a : ℚ) * ((a : ℚ) / ((a + b : ℕ) : ℚ) ^ 5) ^ 2 +
        (b : ℚ) * ((b : ℚ) ^ 2 / ((a + b : ℕ) : ℚ) ^ 5) ^ 2 =
        ((a : ℚ) ^ 3 + (b : ℚ) ^ 5) / ((a + b : ℕ) : ℚ) ^ 10 := by
          field_simp
    _ < ((a + b : ℕ) : ℚ) := by
      apply (div_lt_iff₀ (pow_pos hc 10)).mpr
      calc
        (a : ℚ) ^ 3 + (b : ℚ) ^ 5 < ((a + b : ℕ) : ℚ) ^ 11 := hq
        _ = ((a + b : ℕ) : ℚ) * ((a + b : ℕ) : ℚ) ^ 10 := by ring

end BealLayers
