import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib
import Mathlib.FieldTheory.Finite.Basic

namespace BealLayers

private theorem reduced_natural_fraction {s t : ℕ} (ht : 0 < t) (hst : s.Coprime t) :
    ((s : ℚ) / t).num.natAbs = s ∧ ((s : ℚ) / t).den = t := by
  have hn := Rat.num_div_eq_of_coprime (a := (s : ℤ)) (b := (t : ℤ))
    (by exact_mod_cast ht) (by simpa using hst)
  have hd := Rat.den_div_eq_of_coprime (a := (s : ℤ)) (b := (t : ℤ))
    (by exact_mod_cast ht) (by simpa using hst)
  simp only [Int.cast_natCast] at hn hd
  exact ⟨by rw [hn]; rfl, Int.ofNat_inj.mp hd⟩

/-- The angular coordinate in the conic recovers both entire input marks. -/
theorem halfpower_ray_recovers_marks {a b m n i j : ℕ}
    (hb : 0 < b) (hn : 0 < n) (hab : a.Coprime b) (hmn : m.Coprime n)
    (hray : ((a ^ (i / 2) : ℕ) : ℚ) / (b ^ (j / 2) : ℕ) = (m : ℚ) / n) :
    a ^ (i / 2) = m ∧ b ^ (j / 2) = n := by
  have left := reduced_natural_fraction (Nat.pow_pos hb)
    ((hab.pow_left (i / 2)).pow_right (j / 2))
  have right := reduced_natural_fraction hn hmn
  rw [hray] at left
  exact ⟨left.1.symm.trans right.1, left.2.symm.trans right.2⟩

/-- Fix a positive reduced angular coordinate m/n and a signature. The
three integer roots are necessary and sufficient. Primitivity fixes the
scale and makes the recovered three bases unique. -/
theorem primitive_halfpower_ray_iff {m n i j r : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (hi : 0 < i / 2) (hj : 0 < j / 2) (hr : 0 < r) :
    let a := Nat.nthRoot (i / 2) m
    let b := Nat.nthRoot (j / 2) n
    let c := Nat.nthRoot r (a ^ i + b ^ j)
    (∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧
      A ^ i + B ^ j = C ^ r ∧
      ((A ^ (i / 2) : ℕ) : ℚ) / (B ^ (j / 2) : ℕ) = (m : ℚ) / n) ↔
    a ^ (i / 2) = m ∧ b ^ (j / 2) = n ∧ c ^ r = a ^ i + b ^ j := by
  dsimp only
  constructor
  · rintro ⟨A, B, C, _, hB, _, hcop, heq, hdir⟩
    obtain ⟨hAmark, hBmark⟩ := halfpower_ray_recovers_marks hB hn hcop hmn hdir
    subst m
    subst n
    simp [Nat.nthRoot_pow hi.ne', Nat.nthRoot_pow hj.ne', heq, Nat.nthRoot_pow hr.ne']
  · rintro ⟨hA, hB, hC⟩
    let a := Nat.nthRoot (i / 2) m
    let b := Nat.nthRoot (j / 2) n
    let c := Nat.nthRoot r (a ^ i + b ^ j)
    change a ^ (i / 2) = m at hA
    change b ^ (j / 2) = n at hB
    change c ^ r = a ^ i + b ^ j at hC
    have ha : 0 < a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, hi.ne'] at hA; omega
    have hb : 0 < b := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, hj.ne'] at hB; omega
    have hc : 0 < c := by
      by_contra! hz
      have ha' := Nat.pow_pos (n := i) ha
      simp [Nat.eq_zero_of_le_zero hz, hr.ne'] at hC
      omega
    have hcop : a.Coprime b := by
      rw [← hA, ← hB, Nat.coprime_pow_left_iff hi, Nat.coprime_pow_right_iff hj] at hmn
      exact hmn
    exact ⟨a, b, c, ha, hb, hc, hcop, hC.symm, by rw [hA, hB]⟩

/-- A single primitive marked lift determines all bases on a fixed ray. -/
theorem unique_primitive_halfpower_ray {a b c A B C i j r : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hab : a.Coprime b) (hAB : A.Coprime B)
    (hi : 0 < i / 2) (hj : 0 < j / 2) (hr : 0 < r)
    (h : a ^ i + b ^ j = c ^ r) (h' : A ^ i + B ^ j = C ^ r)
    (hdir : ((a ^ (i / 2) : ℕ) : ℚ) / (b ^ (j / 2) : ℕ) =
      ((A ^ (i / 2) : ℕ) : ℚ) / (B ^ (j / 2) : ℕ)) :
    a = A ∧ b = B ∧ c = C := by
  obtain ⟨h₁, h₂⟩ := halfpower_ray_recovers_marks hb (Nat.pow_pos hB) hab
    ((hAB.pow_left (i / 2)).pow_right (j / 2)) hdir
  have ha' : a = A := by
    simpa [Nat.nthRoot_pow hi.ne'] using congrArg (Nat.nthRoot (i / 2)) h₁
  have hb' : b = B := by
    simpa [Nat.nthRoot_pow hj.ne'] using congrArg (Nat.nthRoot (j / 2)) h₂
  subst A
  subst B
  refine ⟨rfl, rfl, ?_⟩
  simpa [Nat.nthRoot_pow hr.ne'] using congrArg (Nat.nthRoot r) (h.symm.trans h')

/-- If a prime divides the reduced angular denominator exactly once, the
ray contains no primitive H2 point. In the ordered normalized signatures,
the second exponent is at least four. -/
theorem simple_factor_excludes_halfpower_ray {a b m n i j ℓ : ℕ}
    (hb : 0 < b) (hn : 0 < n) (hab : a.Coprime b) (hmn : m.Coprime n)
    (hj : 4 ≤ j) (hs : n.factorization ℓ = 1) :
    ((a ^ (i / 2) : ℕ) : ℚ) / (b ^ (j / 2) : ℕ) ≠ (m : ℚ) / n := by
  intro h
  have hden := (halfpower_ray_recovers_marks hb hn hab hmn h).2
  rw [← hden, Nat.factorization_pow] at hs
  have hmul : (j / 2) * b.factorization ℓ = 1 := by simpa using hs
  have hj' : 2 ≤ j / 2 := by omega
  have heq := Nat.eq_one_of_mul_eq_one_right hmul
  omega

private theorem rat_of_nonnegative_coordinates (x : ℚ) (hx : 0 ≤ x) :
    ((x.num.natAbs : ℕ) : ℚ) / x.den = x := by
  have hsign : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hi : ((x.num.natAbs : ℕ) : ℤ) = x.num := by omega
  have hc : ((x.num.natAbs : ℕ) : ℚ) = x.num := by
    simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ)) hi
  rw [hc, Rat.num_div_den]

/-- An intrinsic point test on a fixed labelled conic. Each rational
coordinate is in canonical reduced form. The three candidate bases depend
only on its numerators and common denominator, even for the coefficient-one
fourth-power label. All tests on the right concern explicit integers. -/
theorem marked_rational_point_iff {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (d e f i j r : ℕ) (hi : 0 < i / 2) (hj : 0 < j / 2) (hr : 0 < r / 2) :
    let a := Nat.nthRoot (i / 2) x.num.natAbs
    let b := Nat.nthRoot (j / 2) y.num.natAbs
    let c := Nat.nthRoot (r / 2) x.den
    (∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧ A.Coprime C ∧ B.Coprime C ∧
      d = A ^ (i % 2) ∧ e = B ^ (j % 2) ∧ f = C ^ (r % 2) ∧ A ^ i + B ^ j = C ^ r ∧
      ((A ^ (i / 2) : ℕ) : ℚ) / (C ^ (r / 2) : ℕ) = x ∧
      ((B ^ (j / 2) : ℕ) : ℚ) / (C ^ (r / 2) : ℕ) = y) ↔
    x.den = y.den ∧ a ^ (i / 2) = x.num.natAbs ∧ b ^ (j / 2) = y.num.natAbs ∧
    c ^ (r / 2) = x.den ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    d = a ^ (i % 2) ∧ e = b ^ (j % 2) ∧ f = c ^ (r % 2) ∧ a ^ i + b ^ j = c ^ r := by
  dsimp only
  constructor
  · rintro ⟨A,B,C,_,_,hC,hab,hac,hbc,hd,he,hf,heq,hx',hy'⟩
    have first := reduced_natural_fraction (Nat.pow_pos hC)
      ((hac.pow_left (i / 2)).pow_right (r / 2))
    have second := reduced_natural_fraction (Nat.pow_pos hC)
      ((hbc.pow_left (j / 2)).pow_right (r / 2))
    rw [hx'] at first
    rw [hy'] at second
    simp only [first.1, second.1, first.2, second.2, Nat.nthRoot_pow hi.ne',
      Nat.nthRoot_pow hj.ne', Nat.nthRoot_pow hr.ne', true_and]
    exact ⟨hab, hac, hbc, hd, he, hf, heq⟩
  · let a := Nat.nthRoot (i / 2) x.num.natAbs
    let b := Nat.nthRoot (j / 2) y.num.natAbs
    let c := Nat.nthRoot (r / 2) x.den
    rintro ⟨hxy,ham,hbm,hcm,hab,hac,hbc,hd,he,hf,heq⟩
    change a ^ (i / 2) = x.num.natAbs at ham
    change b ^ (j / 2) = y.num.natAbs at hbm
    change c ^ (r / 2) = x.den at hcm
    have positive_base (z k v : ℕ) (hk : 0 < k) (hv : v ≠ 0) (hh : z ^ k = v) : 0 < z := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h, hk.ne'] at hh
      exact hv hh.symm
    have hxnum : x.num.natAbs ≠ 0 := by
      intro h
      have hh := rat_of_nonnegative_coordinates x hx.le
      simp [h] at hh
      linarith
    have hynum : y.num.natAbs ≠ 0 := by
      intro h
      have hh := rat_of_nonnegative_coordinates y hy.le
      simp [h] at hh
      linarith
    refine ⟨a,b,c, positive_base _ _ _ hi hxnum ham, positive_base _ _ _ hj hynum hbm,
      positive_base _ _ _ hr x.den_ne_zero hcm, hab,hac,hbc,hd,he,hf,heq,?_,?_⟩
    · rw [ham,hcm]
      exact rat_of_nonnegative_coordinates x hx.le
    · rw [hbm,hcm,hxy]
      exact rat_of_nonnegative_coordinates y hy.le

private theorem layer_power_parity (a k : ℕ) :
    a ^ k = a ^ (k % 2) * (a ^ (k / 2)) ^ 2 := by
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- On the given conic there is no further Diophantine equation to check
at a specified rational point: reduced denominators, exact integer roots,
coprimalities and the three coefficient labels are necessary and sufficient. -/
theorem marked_point_on_given_conic_iff {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (d e f i j r : ℕ) (hi : 0 < i / 2) (hj : 0 < j / 2) (hr : 0 < r / 2)
    (onConic : (d : ℚ) * x ^ 2 + (e : ℚ) * y ^ 2 = f) :
    let a := Nat.nthRoot (i / 2) x.num.natAbs
    let b := Nat.nthRoot (j / 2) y.num.natAbs
    let c := Nat.nthRoot (r / 2) x.den
    (∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧ A.Coprime C ∧ B.Coprime C ∧
      d = A ^ (i % 2) ∧ e = B ^ (j % 2) ∧ f = C ^ (r % 2) ∧ A ^ i + B ^ j = C ^ r ∧
      ((A ^ (i / 2) : ℕ) : ℚ) / (C ^ (r / 2) : ℕ) = x ∧
      ((B ^ (j / 2) : ℕ) : ℚ) / (C ^ (r / 2) : ℕ) = y) ↔
    x.den = y.den ∧ a ^ (i / 2) = x.num.natAbs ∧ b ^ (j / 2) = y.num.natAbs ∧
    c ^ (r / 2) = x.den ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    d = a ^ (i % 2) ∧ e = b ^ (j % 2) ∧ f = c ^ (r % 2) := by
  dsimp only
  have previous := marked_rational_point_iff hx hy d e f i j r hi hj hr
  dsimp only at previous
  rw [previous]
  constructor
  · rintro ⟨hw,hu,hv,hz,hab,hac,hbc,hd,he,hf,_⟩
    exact ⟨hw,hu,hv,hz,hab,hac,hbc,hd,he,hf⟩
  · rintro ⟨hw,hu,hv,hz,hab,hac,hbc,hd,he,hf⟩
    refine ⟨hw,hu,hv,hz,hab,hac,hbc,hd,he,hf,?_⟩
    have hx' := rat_of_nonnegative_coordinates x hx.le
    have hy' := rat_of_nonnegative_coordinates y hy.le
    rw [← hw] at hy'
    have hc := onConic
    rw [← hx', ← hy'] at hc
    have hn : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    field_simp [hn] at hc
    have hnat : d * x.num.natAbs ^ 2 + e * y.num.natAbs ^ 2 = f * x.den ^ 2 := by
      rw [Nat.mul_comm f]
      exact_mod_cast hc
    rw [layer_power_parity _ i, layer_power_parity _ j, layer_power_parity _ r]
    rw [← hd, ← he, ← hf, hu, hv, hz]
    exact hnat

end BealLayers

namespace BealLayers

/-- The two alternatives are the marks of the mixed-exponent H2 reduction. -/
def ConicPowerMark (k d u : ℕ) : Prop :=
  (k = 4 ∧ d = 1 ∧ ∃ t : ℕ, u = t ^ 2) ∨ (k.Prime ∧ Odd k ∧ u = d ^ (k / 2))

private theorem fixed_mark {k d u U : ℕ} (hk : k ≠ 4)
    (hu : ConicPowerMark k d u) (hU : ConicPowerMark k d U) : u = U := by
  rcases hu with ⟨h, _⟩ | ⟨_, _, h⟩
  · exact (hk h).elim
  rcases hU with ⟨h', _⟩ | ⟨_, _, h'⟩
  · exact (hk h').elim
  exact h.trans h'.symm

private theorem integral_conic_of_rat {d e f u v w : ℕ} (hw : 0 < w)
    (eqn : (d : ℚ) * ((u : ℚ)/w)^2 + (e : ℚ) * ((v : ℚ)/w)^2 = f) :
    d * u^2 + e * v^2 = f * w^2 := by
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp [hw'] at eqn
  rw [Nat.mul_comm f]
  exact_mod_cast eqn

private theorem weighted_square_unique {d u v : ℕ} (hd : 0 < d)
    (h : d * u ^ 2 = d * v ^ 2) : u = v :=
  Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_left_cancel hd h)

/-- Fix the coefficients and signature, allowing at most one fourth exponent.
There is at most one positive marked triple on the entire rational conic. -/
theorem fixed_conic_unique_power_marks {d e f i j r u v w U V W : ℕ}
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hw : 0 < w) (hW : 0 < W)
    (hfixed : (i ≠ 4 ∧ j ≠ 4) ∨ (i ≠ 4 ∧ r ≠ 4) ∨ (j ≠ 4 ∧ r ≠ 4))
    (hu : ConicPowerMark i d u) (hv : ConicPowerMark j e v) (hz : ConicPowerMark r f w)
    (hU : ConicPowerMark i d U) (hV : ConicPowerMark j e V) (hZ : ConicPowerMark r f W)
    (h : (d : ℚ) * ((u : ℚ)/w)^2 + (e : ℚ) * ((v : ℚ)/w)^2 = f)
    (h' : (d : ℚ) * ((U : ℚ)/W)^2 + (e : ℚ) * ((V : ℚ)/W)^2 = f) :
    u = U ∧ v = V ∧ w = W := by
  have k := integral_conic_of_rat hw h
  have k' := integral_conic_of_rat hW h'
  rcases hfixed with ⟨hi,hj⟩ | ⟨hi,hr⟩ | ⟨hj,hr⟩
  · obtain rfl := fixed_mark hi hu hU
    obtain rfl := fixed_mark hj hv hV
    exact ⟨rfl, rfl, weighted_square_unique hf (k.symm.trans k')⟩
  · obtain rfl := fixed_mark hi hu hU
    obtain rfl := fixed_mark hr hz hZ
    exact ⟨rfl, weighted_square_unique he (Nat.add_left_cancel (k.trans k'.symm)), rfl⟩
  · obtain rfl := fixed_mark hj hv hV
    obtain rfl := fixed_mark hr hz hZ
    exact ⟨weighted_square_unique hd (Nat.add_right_cancel (k.trans k'.symm)), rfl, rfl⟩

/-- If one input and the output carry fourth exponents, the other powered
input is a fixed positive integer N. Its factorizations give an exact
description of every possible pair of remaining bases x,z. -/
theorem fourth_power_gap_divisors_iff {N x z : ℕ} (hN : 0 < N) :
    x ^ 4 + N = z ^ 4 ↔ ∃ h ∈ N.divisors,
      2 * x ^ 2 + h = N / h ∧ 2 * z ^ 2 = N / h + h := by
  constructor
  · intro eqn
    have hxz : x ^ 2 < z ^ 2 := by nlinarith
    let h := z ^ 2 - x ^ 2
    have hh : 0 < h := Nat.sub_pos_of_lt hxz
    have hsum : h + x ^ 2 = z ^ 2 := Nat.sub_add_cancel hxz.le
    have fac : h * (z ^ 2 + x ^ 2) = N := by nlinarith [congrArg (fun n => n*n) hsum]
    have hdvd : h ∣ N := ⟨z ^ 2 + x ^ 2, fac.symm⟩
    have hdiv : N / h = z ^ 2 + x ^ 2 := by rw [← fac, Nat.mul_div_cancel_left _ hh]
    exact ⟨h, Nat.mem_divisors.mpr ⟨hdvd, hN.ne'⟩, by omega, by omega⟩
  · rintro ⟨h, hdiv, hx, hz⟩
    have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdiv)
    nlinarith only [hmul, congrArg (fun n => n*n) hx, congrArg (fun n => n*n) hz,
      congrArg (fun n => n * h) hx, congrArg (fun n => n * h) hz]

/-- A finite test on the complementary powered value, with both fourth
power bases recovered by integer square roots of explicit half-sums. -/
theorem fixed_fourth_power_fiber_iff {N : ℕ} (hN : 0 < N) :
    (∃ x z : ℕ, 0 < x ∧ 0 < z ∧ x ^ 4 + N = z ^ 4) ↔
    ∃ h ∈ N.divisors,
      let k := N / h
      h < k ∧ 2 * (Nat.sqrt ((k - h) / 2)) ^ 2 + h = k ∧
        2 * (Nat.sqrt ((k + h) / 2)) ^ 2 = k + h := by
  constructor
  · rintro ⟨x,z,hx,_,eqn⟩
    obtain ⟨h,hh,hs,ht⟩ := (fourth_power_gap_divisors_iff hN).mp eqn
    refine ⟨h, hh, ?_⟩
    dsimp only
    have hx2 := Nat.pow_pos (n := 2) hx
    have ex : (N / h - h) / 2 = x ^ 2 := by omega
    have ez : (N / h + h) / 2 = z ^ 2 := by omega
    rw [ex, ez]
    simpa using (show h < N / h ∧ 2 * x ^ 2 + h = N / h ∧ 2 * z ^ 2 = N / h + h from
      ⟨by omega, hs, ht⟩)
  · rintro ⟨h,hh,hlt,hx,hz⟩
    let x := Nat.sqrt ((N / h - h) / 2)
    let z := Nat.sqrt ((N / h + h) / 2)
    change 2 * x ^ 2 + h = N / h at hx
    change 2 * z ^ 2 = N / h + h at hz
    have px : 0 < x := by by_contra! hzero; simp [Nat.eq_zero_of_le_zero hzero] at hx; omega
    have pz : 0 < z := by by_contra! hzero; simp [Nat.eq_zero_of_le_zero hzero] at hz; omega
    exact ⟨x, z, px, pz, (fourth_power_gap_divisors_iff hN).mpr ⟨h, hh, hx, hz⟩⟩

end BealLayers

namespace BealLayers

private theorem four_not_dvd_square_pair {x z : ℕ} (cop : x.Coprime z) :
    ¬ 4 ∣ x ^ 2 + z ^ 2 := by
  intro hd
  have hh : ¬ (2 ∣ x ∧ 2 ∣ z) := by
    rintro ⟨hx, hz⟩
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hx hz) cop
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod x, Nat.pow_mod z] at hd
  have hx := Nat.mod_lt x (by decide : 0 < 4)
  have hz := Nat.mod_lt z (by decide : 0 < 4)
  interval_cases ax : x % 4 <;> interval_cases az : z % 4 <;> norm_num at hd <;> omega

private theorem odd_factor_of_four_free {n : ℕ} (hn : 2 < n) (hf : ¬ 4 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ n := by
  by_cases he : 2 ∣ n
  · obtain ⟨m, hm⟩ := he
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    refine ⟨q, hq, ?_, hm ▸ dvd_mul_of_dvd_right hqm 2⟩
    rintro rfl
    obtain ⟨k, hk⟩ := hqm
    apply hf
    exact ⟨k, by omega⟩
  · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨q, hq, fun eq => he (eq ▸ hqn), hqn⟩

/-- A prime on a difference-of-squares chord divides the intervening perfect-power base. -/
theorem chord_prime_dvd_base {x z b j h t q : ℕ} (hq : q.Prime) (hlt : h < t)
    (hch : q ∣ z ^ (2 ^ h) + x ^ (2 ^ h))
    (eqn : x ^ (2 ^ t) + b ^ j = z ^ (2 ^ t)) : q ∣ b := by
  let : Fact q.Prime := ⟨hq⟩
  have castCh := (ZMod.natCast_eq_zero_iff _ q).mpr hch
  push_cast at castCh
  have hneg := eq_neg_of_add_eq_zero_left castCh
  have hs : (z : ZMod q) ^ (2 ^ (h + 1)) = (x : ZMod q) ^ (2 ^ (h + 1)) := by
    rw [pow_succ (2 : ℕ) h, pow_mul, pow_mul, hneg]
    ring
  obtain ⟨m, hm⟩ := pow_dvd_pow 2 (Nat.succ_le_of_lt hlt)
  have same : (z : ZMod q) ^ (2 ^ t) = (x : ZMod q) ^ (2 ^ t) := by
    rw [hm, pow_mul, pow_mul, hs]
  have he := congrArg (fun n : ℕ => (n : ZMod q)) eqn
  push_cast at he
  have hb : (b : ZMod q) ^ j = 0 := by linear_combination he + same
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by
    by_contra hn
    exact pow_ne_zero j hn hb)

/-- On the h-th chord, every odd prime sees the quotient of the endpoints
with exact multiplicative order 2^(h+1). -/
theorem order_on_binary_chord {x z q h : ℕ} [Fact q.Prime] (cop : x.Coprime z)
    (hq : q.Prime) (hodd : q ≠ 2) (hch : q ∣ z ^ (2 ^ h) + x ^ (2 ^ h)) :
    orderOf ((z : ZMod q) / (x : ZMod q)) = 2 ^ (h+1) := by
  have hsum := (ZMod.natCast_eq_zero_iff _ q).mpr hch
  push_cast at hsum
  have hx : (x : ZMod q) ≠ 0 := by
    intro hz
    have hnz : (2 : ℕ)^h ≠ 0 := by positivity
    have hp : (z : ZMod q) ^ (2 ^ h) = 0 := by simpa [hz, hnz] using hsum
    have hz' : (z : ZMod q) = 0 := by
      by_contra ha
      exact pow_ne_zero _ ha hp
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      ((ZMod.natCast_eq_zero_iff _ _).mp hz) ((ZMod.natCast_eq_zero_iff _ _).mp hz')) cop
  let u := (z : ZMod q) / (x : ZMod q)
  have hu : u ^ (2 ^ h) = -1 := by
    dsimp [u]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hx)]
    linear_combination hsum
  have htwo : (2 : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (mt (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hodd))
  change orderOf u = _
  apply orderOf_eq_prime_pow (p := 2) (n := h)
  · intro hbad
    apply htwo
    linear_combination hu - hbad
  · rw [pow_succ (2 : ℕ) h, pow_mul, hu]
    norm_num

/-- Every quartic (or higher binary) layer contributes an odd prime, forced into
the residue class 1 modulo its level's power of two. -/
theorem prime_on_binary_chord {x z b j t h : ℕ} (hx : 0 < x) (hxz : x < z)
    (cop : x.Coprime z) (hh : 0 < h) (hlt : h < t)
    (eqn : x ^ (2 ^ t) + b ^ j = z ^ (2 ^ t)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ b ∧
      q ∣ z ^ (2 ^ h) + x ^ (2 ^ h) ∧ 2 ^ (h+1) ∣ q - 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  subst h
  have hz : 1 < z := by omega
  have hxp : 0 < x ^ (2 ^ k) := by positivity
  have hzp : 1 < z ^ (2 ^ k) := Nat.one_lt_pow (by positivity) hz
  have hcop := (cop.pow_left (2 ^ k)).pow_right (2 ^ k)
  have hbound : 2 < (x ^ (2 ^ k)) ^ 2 + (z ^ (2 ^ k)) ^ 2 := by nlinarith
  obtain ⟨q, hq, ho, hd⟩ := odd_factor_of_four_free hbound (four_not_dvd_square_pair hcop)
  have hch : q ∣ z ^ (2 ^ (k+1)) + x ^ (2 ^ (k+1)) := by
    simpa only [pow_succ (2 : ℕ) k, pow_mul, Nat.add_comm] using hd
  let : Fact q.Prime := ⟨hq⟩
  have hord := order_on_binary_chord cop hq ho hch
  have hu : (z : ZMod q) / (x : ZMod q) ≠ 0 := by
    intro he
    rw [he, orderOf_zero] at hord
    have : 1 < 2 ^ (k+1+1) := Nat.one_lt_pow (by omega) (by decide)
    omega
  exact ⟨q, hq, ho, chord_prime_dvd_base hq hlt hch eqn, hch,
    hord ▸ ZMod.orderOf_dvd_card_sub_one hu⟩

/-- Two fourth-power marks (on an input and the output) force at least two
distinct primes on the remaining base, for an arbitrary positive exponent. -/
theorem two_primes_of_quartic_chords {x z b j : ℕ} (hx : 0 < x) (hxz : x < z)
    (cop : x.Coprime z) (eqn : x ^ 4 + b ^ j = z ^ 4) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ b ∧ q ∣ b ∧ 4 ∣ q - 1 := by
  obtain ⟨q, hq, ho, hqb, hqs, hqmod⟩ :=
    prime_on_binary_chord (t := 2) (h := 1) hx hxz cop (by decide) (by decide) eqn
  obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd (by omega : z + x ≠ 1)
  have hps : p ∣ z ^ (2^0) + x ^ (2^0) := by simpa using hpz
  refine ⟨p, q, hp, hq, ?_, chord_prime_dvd_base (t := 2) hp (by decide) hps eqn, hqb, hqmod⟩
  rintro rfl
  let : Fact p.Prime := ⟨hp⟩
  have h₀ := order_on_binary_chord (h := 0) cop hp ho hps
  have h₁ := order_on_binary_chord (h := 1) cop hp ho hqs
  norm_num at h₀ h₁
  omega

/-- Distinct levels on the same pair of primitive endpoints produce distinct
primes on the remaining base. Only the first chord is allowed to contribute 2. -/
theorem distinct_binary_chord_primes {x z b j t : ℕ} (hx : 0 < x) (hxz : x < z)
    (cop : x.Coprime z) (eqn : x ^ (2 ^ t) + b ^ j = z ^ (2 ^ t)) :
    ∃ P : Fin t → ℕ, Function.Injective P ∧ ∀ h : Fin t,
      (P h).Prime ∧ P h ∣ b ∧ P h ∣ z ^ (2 ^ h.val) + x ^ (2 ^ h.val) ∧
      (0 < h.val → P h ≠ 2 ∧ 2 ^ (h.val + 1) ∣ P h - 1) := by
  classical
  have each (h : Fin t) : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧
      p ∣ z ^ (2 ^ h.val) + x ^ (2 ^ h.val) ∧
      (0 < h.val → p ≠ 2 ∧ 2 ^ (h.val + 1) ∣ p - 1) := by
    by_cases hz : h.val = 0
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : z+x ≠ 1)
      have hd' : p ∣ z ^ (2 ^ h.val) + x ^ (2 ^ h.val) := by simpa [hz] using hd
      exact ⟨p, hp, chord_prime_dvd_base hp h.isLt hd' eqn, hd', by omega⟩
    · obtain ⟨p,hp,ho,hb,hd,hmod⟩ := prime_on_binary_chord hx hxz cop
        (Nat.pos_of_ne_zero hz) h.isLt eqn
      exact ⟨p, hp, hb, hd, fun _ => ⟨ho,hmod⟩⟩
  choose P prime prop using each
  have apart (h k : Fin t) (hk : h.val < k.val) : P h ≠ P k := by
    intro he
    let : Fact (P k).Prime := ⟨prime k⟩
    have ho := ((prop k).2.2 (by omega)).1
    have hh := order_on_binary_chord (h := h.val) cop (prime k) ho (he ▸ (prop h).2.1)
    have hK := order_on_binary_chord (h := k.val) cop (prime k) ho (prop k).2.1
    have hhK := (Nat.pow_right_inj (by decide : 1 < 2)).mp (hh.symm.trans hK)
    omega
  refine ⟨P, ?_, fun h => ⟨prime h, prop h⟩⟩
  intro h k he
  apply Fin.ext
  by_contra hd
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · exact apart h k hlt he
  · exact apart k h hgt he.symm

/-- If the first leg and the output both have a fourth-power lift and their
bases are coprime, the other base cannot be any power of a single prime. -/
theorem no_prime_power_between_fourth_marks {a b c i j r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime c)
    (hA : ∃ x : ℕ, a ^ i = x ^ 4) (hC : ∃ z : ℕ, c ^ r = z ^ 4)
    (hB : ∃ p k : ℕ, p.Prime ∧ b = p ^ k) : a ^ i + b ^ j ≠ c ^ r := by
  rintro he
  obtain ⟨x, hx⟩ := hA
  obtain ⟨z, hz⟩ := hC
  obtain ⟨p, k, hp, hbpk⟩ := hB
  have hpos : 0 < x := by
    have hxa : 0 < a ^ i := by positivity
    by_contra h
    have hzero : x = 0 := by omega
    simp [hzero] at hx
    omega
  have hrts : x.Coprime z := by
    by_contra h
    obtain ⟨l,hl,hlx,hlz⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hla := hl.dvd_of_dvd_pow (hx ▸ dvd_pow hlx (by decide : (4:ℕ) ≠ 0))
    have hlc := hl.dvd_of_dvd_pow (hz ▸ dvd_pow hlz (by decide : (4:ℕ) ≠ 0))
    exact (Nat.not_coprime_of_dvd_of_dvd hl.one_lt hla hlc) cop
  rw [hx, hz] at he
  have hlt : x < z := by
    apply lt_of_not_ge
    intro hle
    have hpge := Nat.pow_le_pow_left hle 4
    have hbj : 0 < b ^ j := by positivity
    omega
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, _⟩ := two_primes_of_quartic_chords hpos hlt hrts he
  rw [hbpk] at h₁ h₂
  exact hne (((Nat.prime_dvd_prime_iff_eq hp₁ hp).mp (hp₁.dvd_of_dvd_pow h₁)).trans
    ((Nat.prime_dvd_prime_iff_eq hp₂ hp).mp (hp₂.dvd_of_dvd_pow h₂)).symm)

end BealLayers

namespace BealLayers

/-- A forced lower bound on the remaining base, quadratic in the exponent
of the binary depth on a logarithmic scale. -/
theorem height_of_binary_chords {x z b j t : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (cop : x.Coprime z)
    (eqn : x ^ (2 ^ t) + b ^ j = z ^ (2 ^ t)) :
    2 ^ (t * (t + 1) / 2) ≤ b := by
  classical
  obtain ⟨P, inj, hP⟩ := distinct_binary_chord_primes hx hxz cop eqn
  have lower (h : Fin t) : 2 ^ (h.val + 1) ≤ P h := by
    by_cases hz : h.val = 0
    · simpa [hz] using (hP h).1.two_le
    · have hp := (hP h).1.two_le
      have hd := ((hP h).2.2.2 (Nat.pos_of_ne_zero hz)).2
      exact le_trans (Nat.le_of_dvd (by omega) hd) (Nat.sub_le _ _)
  have divides : (∏ h, P h) ∣ b := by
    apply Fintype.prod_dvd_of_isRelPrime
    · intro h k hne
      apply Nat.coprime_iff_isRelPrime.mp
      apply ((hP h).1.coprime_iff_not_dvd).mpr
      intro hd
      exact hne (inj ((Nat.prime_dvd_prime_iff_eq (hP h).1 (hP k).1).mp hd))
    · exact fun h => (hP h).2.1
  have exps : (∑ h : Fin t, (h.val + 1)) = t * (t+1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k+1) t, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    apply Nat.eq_div_of_mul_eq_left (by decide)
    rw [Nat.add_mul, Finset.sum_range_id_mul_two]
    cases t with
    | zero => simp
    | succ t =>
      simp
      ring
  calc
    2 ^ (t * (t + 1) / 2) = ∏ h : Fin t, 2 ^ (h.val + 1) := by
      rw [← exps, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ h, P h := Finset.prod_le_prod' (fun h _ => lower h)
    _ ≤ b := Nat.le_of_dvd hb divides

end BealLayers

namespace BealLayers

private theorem principal_unit_exponent {p k t : ℕ} (hp : p.Prime)
    (ht : t.Coprime p) :
    ((t : ZMod (p ^ (k + 1))) ^ (p - 1)) ^ (p ^ k) = 1 := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.ModEq.pow_totient (ht.pow_right (k + 1)))
  simpa only [Nat.cast_one, Nat.cast_pow, Nat.totient_prime_pow_succ hp,
    ← pow_mul, Nat.mul_comm (p - 1) (p ^ k)] using h

/-- A powered direction lying in the image of a p^k-th power modulo p^(k+1)
has trivial principal-unit component if its exponent is coprime to p. -/
theorem ramified_direction_unit {p k b c j r : ℕ}
    (hp : p.Prime) (hb : b.Coprime p) (hc : c.Coprime p)
    (hj : j.Coprime p) (hr : p ^ k ∣ r)
    (he : b ^ j ≡ c ^ r [MOD p ^ (k + 1)]) :
    b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)] := by
  let U : ZMod (p ^ (k + 1)) := (b : ZMod (p ^ (k + 1))) ^ (p - 1)
  have hu : U ^ (p ^ k) = 1 := principal_unit_exponent hp hb
  obtain ⟨s, hs⟩ := hr
  have hbc : (b : ZMod (p ^ (k + 1))) ^ j = (c : ZMod (p ^ (k + 1))) ^ r := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have hv : U ^ j = 1 := calc
    U ^ j = ((b : ZMod (p ^ (k + 1))) ^ j) ^ (p - 1) := by
      dsimp [U]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = (((c : ZMod (p ^ (k + 1))) ^ (p - 1)) ^ (p ^ k)) ^ s := by
      rw [hbc, hs, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ = 1 := by rw [principal_unit_exponent hp hc, one_pow]
  have hord := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hv)
    (orderOf_dvd_iff_pow_eq_one.mpr hu)
  rw [(hj.pow_right k).gcd_eq_one] at hord
  have hh : U = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_one] using hh

/-- Removing the p-divisible summand of a primitive Beal layer at precision
p^(k+1) gives a necessary congruence at the other summand. -/
theorem ramified_layer_obstruction {p k a b c i j r : ℕ}
    (hp : p.Prime) (ha : p ∣ a) (hab : a.Coprime b) (hac : a.Coprime c)
    (hi : k + 1 ≤ i) (hj : j.Coprime p) (hr : p ^ k ∣ r)
    (he : a ^ i + b ^ j = c ^ r) :
    b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)] := by
  have hb : b.Coprime p := (hab.coprime_dvd_left ha).symm
  have hc : c.Coprime p := (hac.coprime_dvd_left ha).symm
  have hd : p ^ (k + 1) ∣ a ^ i :=
    (pow_dvd_pow_of_dvd ha _).trans (pow_dvd_pow a hi)
  have hz : ((a ^ i : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply ramified_direction_unit hp hb hc hj hr
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_add, hz, zero_add] using
    congrArg (fun n : ℕ => (n : ZMod (p ^ (k + 1)))) he

/-- In the (3,5,11) layer, the unramified base must be a tenth root of one
modulo 121 whenever the other summand's base is divisible by 11. -/
theorem ramified_3511 {a b c : ℕ}
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (he : a ^ 3 + b ^ 5 = c ^ 11) :
    (11 ∣ a → b ^ 10 ≡ 1 [MOD 121]) ∧ (11 ∣ b → a ^ 10 ≡ 1 [MOD 121]) := by
  constructor
  · intro h
    exact ramified_layer_obstruction (k := 1) (by decide : Nat.Prime 11)
      h hab hac (by decide) (by decide) (by decide) he
  · intro h
    rw [Nat.add_comm] at he
    exact ramified_layer_obstruction (k := 1) (by decide : Nat.Prime 11)
      h hab.symm hbc (by decide) (by decide) (by decide) he

/-- In these two complete residue classes the signature (3,5,11) has no
solution for any positive or zero choice of the third base. -/
theorem ramified_3511_forbidden_classes {a b : ℕ}
    (ha : 11 ∣ a) (hb : b ≡ 2 [MOD 121]) (c : ℕ) : a ^ 3 + b ^ 5 ≠ c ^ 11 := by
  intro he
  have hp : Nat.Prime 11 := by decide
  have hbn : ¬ 11 ∣ b := by
    intro h
    have hmod := hb.of_dvd (by decide : 11 ∣ 121)
    exact (by decide : ¬ (2 ≡ 0 [MOD 11]))
      (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have hc : c.Coprime 11 := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hsum : 11 ∣ a ^ 3 + b ^ 5 := by
      rw [he, pow_succ]
      exact dvd_mul_of_dvd_right h _
    have hleft : 11 ∣ a ^ 3 := by
      rw [pow_succ]
      exact dvd_mul_of_dvd_right ha _
    exact hbn (hp.dvd_of_dvd_pow ((Nat.dvd_add_right hleft).mp hsum))
  have hpow : b ^ 5 ≡ c ^ 11 [MOD 11 ^ (1 + 1)] := by
    have hd : 11 ^ 2 ∣ a ^ 3 :=
      (pow_dvd_pow_of_dvd ha 2).trans (pow_dvd_pow a (by decide))
    have hz := (ZMod.natCast_eq_zero_iff (a ^ 3) (11 ^ 2)).mpr hd
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_add, hz, zero_add] using
      congrArg (fun n : ℕ => (n : ZMod (11 ^ 2))) he
  have htest := ramified_direction_unit (k := 1) hp
    (hp.coprime_iff_not_dvd.mpr hbn).symm hc (by decide : Nat.Coprime 5 11)
    (by decide : 11 ^ 1 ∣ 11) hpow
  exact (by decide : ¬ (2 ^ 10 ≡ 1 [MOD 121])) ((hb.pow 10).symm.trans htest)

/-- A rational point on the diagonal of the twisted cone forces all three
old square-character tests, for any divisor moduli. -/
theorem diagonal_passes_quadratic_tests {a b c n : ℕ}
    (he : a + b = c * n ^ 2) (d : ℕ) :
    (d ∣ a → IsSquare ((b : ZMod d) * (c : ZMod d))) ∧
    (d ∣ b → IsSquare ((a : ZMod d) * (c : ZMod d))) ∧
    (d ∣ c → IsSquare (-((a : ZMod d) * (b : ZMod d)))) := by
  have hz : (a : ZMod d) + b = c * (n : ZMod d) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun t : ℕ => (t : ZMod d)) he
  constructor
  · intro hd
    have ha := (ZMod.natCast_eq_zero_iff a d).mpr hd
    rw [ha, zero_add] at hz
    refine ⟨(c : ZMod d) * n, ?_⟩
    rw [hz]
    ring
  constructor
  · intro hd
    have hb := (ZMod.natCast_eq_zero_iff b d).mpr hd
    rw [hb, add_zero] at hz
    refine ⟨(c : ZMod d) * n, ?_⟩
    rw [hz]
    ring
  · intro hd
    have hc := (ZMod.natCast_eq_zero_iff c d).mpr hd
    rw [hc, zero_mul] at hz
    have hz' : (b : ZMod d) + a = 0 := by rw [add_comm]; exact hz
    have hb : (b : ZMod d) = -a := eq_neg_of_add_eq_zero_left hz'
    exact ⟨a, by rw [hb]; ring⟩

/-- An infinite family of primitive coefficient triples passes every signed
quadratic test and has positive rational diagonal points. No choice of the
hypotenuse base can make their first two power marks a (3,5,11) solution. -/
theorem strict_ramified_filter_family (t : ℕ) :
    let a := 11 * (572 * t ^ 2 + 52 * t + 1)
    let n := 22 * t + 1
    a.Coprime 2 ∧ a.Coprime 13 ∧
    (∀ d : ℕ, (d ∣ a → IsSquare ((2 : ZMod d) * 13)) ∧
      (d ∣ 2 → IsSquare ((a : ZMod d) * 13)) ∧
      (d ∣ 13 → IsSquare (-((a : ZMod d) * 2)))) ∧
    ((a : ℚ) * (1 / (n : ℚ)) ^ 2 + 2 * (1 / (n : ℚ)) ^ 2 = 13) ∧
    (∀ c : ℕ, a ^ 3 + 2 ^ 5 ≠ c ^ 11) := by
  dsimp only
  let a := 11 * (572 * t ^ 2 + 52 * t + 1)
  let n := 22 * t + 1
  have hd : a + 2 = 13 * n ^ 2 := by dsimp [a, n]; ring
  have hn : 0 < (n : ℚ) := by dsimp [n]; positivity
  have ha2 : a.Coprime 2 := Nat.coprime_two_right.mpr
    ⟨11 * (286 * t ^ 2 + 26 * t) + 5, by dsimp [a]; ring⟩
  have ha13 : a.Coprime 13 := by
    apply Nat.Coprime.symm
    apply (by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr
    intro h
    have hdvd : 13 ∣ a + 2 := hd ▸ dvd_mul_right _ _
    exact (by decide : ¬ 13 ∣ 2) ((Nat.dvd_add_right h).mp hdvd)
  refine ⟨ha2, ha13, fun d => ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using diagonal_passes_quadratic_tests hd d
  · have he : (a : ℚ) + 2 = 13 * (n : ℚ) ^ 2 := by exact_mod_cast hd
    change (a : ℚ) * (1 / (n : ℚ)) ^ 2 + 2 * (1 / (n : ℚ)) ^ 2 = 13
    field_simp
    linarith
  · exact ramified_3511_forbidden_classes (dvd_mul_right _ _) (by rfl)

end BealLayers

namespace BealLayers

/-- Sharp local projection of the ramified layer. The residue is itself a
p^k-th root when the Euler condition holds. The statement is about one
finite quotient and does not assume an integer solution. -/
theorem principal_unit_lift_iff {p k b j : ℕ}
    (hp : p.Prime) (hb : b.Coprime p) (hj : j.Coprime p) :
    (∃ c : ℕ, c.Coprime p ∧ b ^ j ≡ c ^ (p ^ k) [MOD p ^ (k + 1)]) ↔
      b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)] := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ramified_direction_unit hp hb hc hj (dvd_refl _) h
  · intro h
    let B : ZMod (p ^ (k + 1)) := b
    have hB : B ^ (p - 1) = 1 := by
      simpa only [B, Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    have hBp : B ^ p = B := by
      calc
        B ^ p = B ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
        _ = B := by rw [pow_succ B (p - 1), hB, one_mul]
    have fixed (n : ℕ) : B ^ (p ^ n) = B := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ p n, pow_mul, ih, hBp]
    refine ⟨b ^ j, hb.pow_left _, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_pow]
    change B ^ j = (B ^ j) ^ (p ^ k)
    rw [← pow_mul, Nat.mul_comm j _, pow_mul, fixed]

/-- When 11 divides A and the other base is an 11-adic unit, this condition
classifies precisely the pairs of power marks that lift modulo 121. -/
theorem mod_121_marked_layer_iff {a b : ℕ} (ha : 11 ∣ a) (hb : b.Coprime 11) :
    (∃ c : ℕ, c.Coprime 11 ∧ a ^ 3 + b ^ 5 ≡ c ^ 11 [MOD 121]) ↔
      b ^ 10 ≡ 1 [MOD 121] := by
  have hda : 11 ^ 2 ∣ a ^ 3 :=
    (pow_dvd_pow_of_dvd ha _).trans (pow_dvd_pow a (by decide))
  have hzero : a ^ 3 ≡ 0 [MOD 121] := Nat.modEq_zero_iff_dvd.mpr hda
  have hsum : a ^ 3 + b ^ 5 ≡ b ^ 5 [MOD 121] := by
    simpa only [zero_add] using hzero.add_right (b ^ 5)
  have h := principal_unit_lift_iff (k := 1) (by decide : Nat.Prime 11)
    hb (by decide : Nat.Coprime 5 11)
  constructor
  · rintro ⟨c, hc, he⟩
    exact h.mp ⟨c, hc, hsum.symm.trans he⟩
  · intro he
    obtain ⟨c, hc, hbc⟩ := h.mpr he
    exact ⟨c, hc, hsum.trans hbc⟩

end BealLayers

namespace BealLayers

private theorem remove_vanishing_summand {p k a b c i j r : ℕ}
    (ha : p ∣ a) (hi : k + 1 ≤ i) (he : a ^ i + b ^ j = c ^ r) :
    b ^ j ≡ c ^ r [MOD p ^ (k + 1)] := by
  have hd : p ^ (k + 1) ∣ a ^ i :=
    (pow_dvd_pow_of_dvd ha _).trans (pow_dvd_pow a hi)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add]
    using congrArg (fun x : ℕ => (x : ZMod (p ^ (k + 1)))) he

/-- At a divisor of the hypotenuse, squaring removes the sign between the
summands. For odd p the factor two preserves coprimality of the exponent. -/
theorem ramified_hypotenuse_test {p k a b c i j r : ℕ}
    (hp : p.Prime) (hp2 : p.Coprime 2) (hpc : p ∣ c)
    (hac : a.Coprime c) (hbc : b.Coprime c)
    (hi : p ^ k ∣ i) (hj : j.Coprime p) (hr : k + 1 ≤ r)
    (he : a ^ i + b ^ j = c ^ r) :
    b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)] := by
  have hpow : p ^ (k + 1) ∣ c ^ r :=
    (pow_dvd_pow_of_dvd hpc _).trans (pow_dvd_pow c hr)
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hpow
  have h : (a : ZMod (p ^ (k + 1))) ^ i + (b : ZMod (p ^ (k + 1))) ^ j = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using
      (congrArg (fun x : ℕ => (x : ZMod (p ^ (k + 1)))) he).trans hzero
  have neg : (b : ZMod (p ^ (k + 1))) ^ j = -(a : ZMod (p ^ (k + 1))) ^ i := by
    apply eq_neg_of_add_eq_zero_left
    exact (add_comm _ _).trans h
  apply ramified_direction_unit hp (hbc.coprime_dvd_right hpc) (hac.coprime_dvd_right hpc)
    (hj.mul_left hp2.symm) (dvd_mul_of_dvd_left hi 2)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [Nat.cast_pow, pow_mul, neg, neg_sq]

/-- The hard signature has a signed test for each ordered choice of a
vanishing base and a different base carrying the ramified exponent. -/
theorem all_six_ramified_tests_3511 {a b c : ℕ}
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (he : a ^ 3 + b ^ 5 = c ^ 11) :
    (11 ∣ a → b ^ 10 ≡ 1 [MOD 121]) ∧
    (11 ∣ b → a ^ 10 ≡ 1 [MOD 121]) ∧
    (5 ∣ a → c ^ 4 ≡ 1 [MOD 25]) ∧
    (5 ∣ c → a ^ 4 ≡ 1 [MOD 25]) ∧
    (3 ∣ b → c ^ 2 ≡ 1 [MOD 9]) ∧
    (3 ∣ c → b ^ 2 ≡ 1 [MOD 9]) := by
  obtain ⟨h11a, h11b⟩ := ramified_3511 hab hac hbc he
  have sw : b ^ 5 + a ^ 3 = c ^ 11 := (Nat.add_comm _ _).trans he
  refine ⟨h11a, h11b, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ramified_direction_unit (k := 1) (by decide : Nat.Prime 5)
      (hac.symm.coprime_dvd_right h) (hab.symm.coprime_dvd_right h)
      (by decide : Nat.Coprime 11 5) (by decide : 5 ^ 1 ∣ 5)
      (remove_vanishing_summand (k := 1) h (by decide) he).symm
  · intro h
    exact ramified_hypotenuse_test (k := 1) (by decide : Nat.Prime 5)
      (by decide) h hbc hac (by decide) (by decide) (by decide) sw
  · intro h
    exact ramified_direction_unit (k := 1) (by decide : Nat.Prime 3)
      (hbc.symm.coprime_dvd_right h) (hab.coprime_dvd_right h)
      (by decide : Nat.Coprime 11 3) (by decide : 3 ^ 1 ∣ 3)
      (remove_vanishing_summand (k := 1) h (by decide) sw).symm
  · intro h
    exact ramified_hypotenuse_test (k := 1) (by decide : Nat.Prime 3)
      (by decide) h hac hbc (by decide) (by decide) (by decide) he

end BealLayers
