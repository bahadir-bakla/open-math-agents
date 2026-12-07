import BealSpectral

/-! Frey models for the marked layers and their invariants and local reductions. -/

namespace BealLayers

open WeierstrassCurve
open IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing

/-- The three branch points of the double cover are 0, x, and -y. -/
def freyModel {R : Type*} [CommRing R] (x y : R) : WeierstrassCurve R :=
  ⟨0, y - x, 0, -x*y, 0⟩

theorem frey_invariants {R : Type*} [CommRing R] (x y : R) :
    (freyModel x y).c₄ = 16 * (x^2 + x*y + y^2) ∧
      (freyModel x y).Δ = 16 * (x*y*(x+y))^2 := by
  constructor <;> simp [freyModel, c₄, Δ, b₂, b₄, b₆, b₈] <;> ring

/-- A unit fourth invariant makes an integral equation already minimal. -/
theorem minimal_of_c₄_unit (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R]
    (h : valuation K (maximalIdeal R) W.c₄ = 1) : W.IsMinimal R := by
  constructor
  constructor
  · simpa only [one_smul] using (inferInstance : W.IsIntegral R)
  intro C hC hval
  let v := valuation K (maximalIdeal R)
  let : (C • W).IsIntegral R := hC
  have bound : v (C • W).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R (C • W)]
    exact valuation_le_one _ _
  rw [variableChange_c₄, map_mul, map_pow, show v W.c₄ = 1 from h, mul_one] at bound
  have h₁ : v (↑C.u⁻¹ : K) ≤ 1 := by
    by_contra! hneg
    exact (not_lt_of_ge bound) (one_lt_pow₀ hneg (by decide))
  have h₁₂ : v (↑C.u⁻¹ : K) ^ 12 ≤ 1 := pow_le_one₀ zero_le h₁
  simp only [one_smul]
  apply Subtype.coe_le_coe.mp
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ]
  change v _ ≤ v _
  rw [map_mul, map_pow]
  simpa only [mul_one, one_mul, mul_comm (v W.Δ)] using mul_le_mul_right h₁₂ (v W.Δ)

private theorem minimal_of_unit_delta (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R]
    (h : valuation K (maximalIdeal R) W.Δ = 1) : W.IsMinimal R := by
  constructor
  constructor
  · simpa only [one_smul] using (inferInstance : W.IsIntegral R)
  intro C hC hval
  simp only [one_smul]
  apply Subtype.coe_le_coe.mp
  rw [valuation_Δ_aux_eq_of_isIntegral R W, h]
  exact (valuation_Δ_aux R (C • W)).property

private theorem frey_padic_unit {p n : ℕ} [Fact p.Prime] :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n : ℚ_[p]) = 1 ↔ ¬ p ∣ n := by
  rw [← map_natCast (algebraMap ℤ_[p] ℚ_[p]), valuation_eq_one_iff_notMem]
  change ¬ (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff]

private theorem frey_padic_nonunit {p n : ℕ} [Fact p.Prime] :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n : ℚ_[p]) < 1 ↔ p ∣ n := by
  rw [← map_natCast (algebraMap ℤ_[p] ℚ_[p]), valuation_lt_one_iff_mem]
  change (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff]

private theorem frey_aux_unit {x y p : ℕ} (hc : x.Coprime y) (hp : p.Prime)
    (hd : p ∣ x*y*(x+y)) : ¬ p ∣ x^2 + x*y + y^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have cop : ¬ ((x : ZMod p) = 0 ∧ (y : ZMod p) = 0) := by
    rintro ⟨hx,hy⟩
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt
      ((ZMod.natCast_eq_zero_iff _ _).mp hx) ((ZMod.natCast_eq_zero_iff _ _).mp hy)) hc
  intro he
  have poly := (ZMod.natCast_eq_zero_iff _ _).mpr he
  push_cast at poly
  rcases hp.dvd_mul.mp hd with hxy | hsum
  · rcases hp.dvd_mul.mp hxy with h | h
    · have hx := (ZMod.natCast_eq_zero_iff _ _).mpr h
      simp [hx] at poly
      exact cop ⟨hx,poly⟩
    · have hy := (ZMod.natCast_eq_zero_iff _ _).mpr h
      simp [hy] at poly
      exact cop ⟨poly,hy⟩
  · have hsumZ := (ZMod.natCast_eq_zero_iff _ _).mpr hsum
    push_cast at hsumZ
    have hy : (y : ZMod p) = -(x : ZMod p) := eq_neg_of_add_eq_zero_right hsumZ
    have hx2 : (x : ZMod p)^2 = 0 := by rw [hy] at poly; linear_combination poly
    have hx : (x : ZMod p) = 0 := by simpa using hx2
    exact cop ⟨hx,by simp [hy,hx]⟩

/-- At every odd prime the global integral model is already minimal and has
good reduction off xy(x+y), and multiplicative reduction on its support. -/
theorem frey_odd_reduction {x y p : ℕ} (hc : x.Coprime y) [hp' : Fact p.Prime]
    (hp2 : p ≠ 2) :
    let E := freyModel (x : ℚ_[p]) (y : ℚ_[p])
    (¬ p ∣ x*y*(x+y) → E.HasGoodReduction ℤ_[p]) ∧
      (p ∣ x*y*(x+y) → E.HasMultiplicativeReduction ℤ_[p]) := by
  dsimp only
  let E := freyModel (x : ℚ_[p]) (y : ℚ_[p])
  have hp := hp'.out
  let : E.IsIntegral ℤ_[p] := ⟨⟨freyModel (x : ℤ_[p]) (y : ℤ_[p]), by
    ext <;> simp [E, freyModel, baseChange]⟩⟩
  have h16 : ¬ p ∣ 16 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^4 by exact h)))
  have delta : E.Δ = ((16 * (x*y*(x+y))^2 : ℕ) : ℚ_[p]) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
      (frey_invariants (x : ℚ_[p]) (y : ℚ_[p])).2
  have C4 : E.c₄ = ((16 * (x^2 + x*y + y^2) : ℕ) : ℚ_[p]) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
      (frey_invariants (x : ℚ_[p]) (y : ℚ_[p])).1
  constructor
  · intro hd
    have good : valuation ℚ_[p] (maximalIdeal ℤ_[p]) E.Δ = 1 := by
      rw [delta, frey_padic_unit]
      exact fun h => hd (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left h16))
    exact { toIsMinimal := minimal_of_unit_delta ℤ_[p] E good, goodReduction := good }
  · intro hd
    have bad : valuation ℚ_[p] (maximalIdeal ℤ_[p]) E.Δ < 1 := by
      rw [delta, frey_padic_nonunit]
      exact dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _
    have unit : valuation ℚ_[p] (maximalIdeal ℤ_[p]) E.c₄ = 1 := by
      rw [C4, frey_padic_unit]
      exact fun h => frey_aux_unit hc hp hd ((hp.dvd_mul.mp h).resolve_left h16)
    exact { toIsMinimal := minimal_of_c₄_unit ℤ_[p] E unit,
            badReduction := bad, multiplicativeReduction := unit }

theorem frey_affine_equation (x y u v : ℚ) :
    (freyModel x y).toAffine.Equation u v ↔ v ^ 2 = u * (u-x) * (u+y) := by
  rw [Affine.equation_iff]
  simp [freyModel]
  ring_nf

/-- The finite rational points of order dividing two are exactly the three
affine branch points. The point at infinity is the fourth two-torsion point. -/
theorem frey_two_torsion (x y u v : ℚ) (hx : 0 < x) (hy : 0 < y) :
    (∃ h : (freyModel x y).toAffine.Nonsingular u v,
      2 • (Affine.Point.some u v h) = 0) ↔
      v = 0 ∧ (u = 0 ∨ u = x ∨ u = -y) := by
  classical
  have delta : (freyModel x y).Δ ≠ 0 := by rw [(frey_invariants x y).2]; positivity
  have ns := (freyModel x y).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (x := u) (y := v) delta
  have eqn := frey_affine_equation x y u v
  have tors (h : (freyModel x y).toAffine.Nonsingular u v) :
      2 • (Affine.Point.some u v h) = 0 ↔ v = 0 := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
    simp [Affine.negY,freyModel]
    constructor <;> intro k <;> linarith
  constructor
  · rintro ⟨h,ht⟩
    have hv := (tors h).mp ht
    refine ⟨hv,?_⟩
    have hh := (eqn.mp (ns.mpr h)).symm
    rw [hv, zero_pow (by decide : 2 ≠ 0)] at hh
    rcases mul_eq_zero.mp hh with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
  · rintro ⟨hv,roots⟩
    have h : (freyModel x y).toAffine.Nonsingular u v := by
      apply ns.mp
      apply eqn.mpr
      rcases roots with h | h | h <;> simp [hv,h]
    exact ⟨h,(tors h).mpr hv⟩

/-- The exact valuation of the global discriminant at each odd prime,
uniformly in the exponent signature. -/
theorem frey_discriminant_at_odd_prime {a b c i j r p : ℕ} [hp' : Fact p.Prime]
    (hp2 : p ≠ 2) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (eqn : a^i+b^j=c^r) :
    padicValRat p (freyModel ((a : ℚ)^i) ((b : ℚ)^j)).Δ =
      2 * (i * padicValNat p a + j * padicValNat p b + r * padicValNat p c : ℕ) := by
  have h16 : ¬ p ∣ 16 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp'.out Nat.prime_two).mp
      (hp'.out.dvd_of_dvd_pow (show p ∣ 2^4 by exact h)))
  have cast : (a : ℚ)^i+(b : ℚ)^j=(c : ℚ)^r := by exact_mod_cast eqn
  have rat16 : padicValRat p (16 : ℚ) = 0 := by
    change padicValRat p ((16 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd h16, Nat.cast_zero]
  rw [(frey_invariants _ _).2, cast,padicValRat.mul (by norm_num) (by positivity),rat16,
    zero_add,padicValRat.pow,padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity)]
  simp [padicValRat.pow]

end BealLayers

namespace BealLayers

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- For A = 4u-1 and B = 16v, the transformed integral model. -/
def freyDyadicModel {R : Type*} [CommRing R] (u v : R) : WeierstrassCurve R :=
  ⟨1,4*v-u,0,-(4*u-1)*v,0⟩

theorem frey_dyadic_invariants {R : Type*} [CommRing R] (u v : R) :
    let A := 4*u-1
    let B := 16*v
    (freyDyadicModel u v).c₄ = A^2 + A*B + B^2 ∧
      (freyDyadicModel u v).Δ = (A*v*(A+B))^2 := by
  dsimp only
  constructor <;> simp [freyDyadicModel,c₄,Δ,b₂,b₄,b₆,b₈] <;> ring

/-- The dyadic equation is Q-isomorphic by one explicit admissible change
to the Frey curve for these oriented signed marks. -/
theorem frey_dyadic_change (u v : ℚ) :
    (⟨Units.mk0 2 (by norm_num),0,1,0⟩ : VariableChange ℚ) • freyModel (4*u-1) (16*v) =
      freyDyadicModel u v := by
  ext <;> norm_num [variableChange_def,freyModel,freyDyadicModel] <;> ring

private theorem dyadic_unit (n : ℤ) :
    valuation ℚ_[2] (maximalIdeal ℤ_[2]) (n : ℚ_[2]) = 1 ↔ (n : ZMod 2) ≠ 0 := by
  rw [← map_intCast (algebraMap ℤ_[2] ℚ_[2]), valuation_eq_one_iff_notMem]
  change ¬ (n : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] ↔ _
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]

private theorem dyadic_nonunit (n : ℤ) :
    valuation ℚ_[2] (maximalIdeal ℤ_[2]) (n : ℚ_[2]) < 1 ↔ (n : ZMod 2) = 0 := by
  rw [← map_intCast (algebraMap ℤ_[2] ℚ_[2]), valuation_lt_one_iff_mem]
  change (n : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] ↔ _
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]

/-- The displayed model is minimal at 2. It has good reduction when
B/16 is odd and multiplicative reduction when B/16 is even. -/
theorem frey_dyadic_reduction (u v : ℤ) :
    let E := freyDyadicModel (u : ℚ_[2]) (v : ℚ_[2])
    E.IsMinimal ℤ_[2] ∧
      (¬ (2 : ℤ) ∣ v → E.HasGoodReduction ℤ_[2]) ∧
      ((2 : ℤ) ∣ v → E.HasMultiplicativeReduction ℤ_[2]) := by
  dsimp only
  let E := freyDyadicModel (u : ℚ_[2]) (v : ℚ_[2])
  have lift4 : ((4 : ℤ_[2]) : ℚ_[2]) = 4 := by
    change algebraMap ℤ_[2] ℚ_[2] (4 : ℤ_[2]) = 4
    exact map_ofNat _ 4
  let : E.IsIntegral ℤ_[2] := ⟨⟨freyDyadicModel (u : ℤ_[2]) (v : ℤ_[2]), by
    ext <;> simp [E, freyDyadicModel, baseChange,lift4]⟩⟩
  let A : ℤ := 4*u-1
  let B : ℤ := 16*v
  have h4 : (4 : ZMod 2) = 0 := by decide
  have h16 : (16 : ZMod 2) = 0 := by decide
  have a2 : (A : ZMod 2) = -1 := by simp [A,h4]
  have b2 : (B : ZMod 2) = 0 := by simp [B,h16]
  have c4 : E.c₄ = ((A^2+A*B+B^2 : ℤ) : ℚ_[2]) := by
    simpa [A,B] using (frey_dyadic_invariants (u : ℚ_[2]) (v : ℚ_[2])).1
  have delta : E.Δ = (((A*v*(A+B))^2 : ℤ) : ℚ_[2]) := by
    simpa [A,B] using (frey_dyadic_invariants (u : ℚ_[2]) (v : ℚ_[2])).2
  have res : (((A*v*(A+B))^2 : ℤ) : ZMod 2) = (v : ZMod 2)^2 := by
    simp [a2,b2]
  have unit : valuation ℚ_[2] (maximalIdeal ℤ_[2]) E.c₄ = 1 := by
    rw [c4,dyadic_unit]
    simp [a2,b2]
  have min := minimal_of_c₄_unit ℤ_[2] E unit
  refine ⟨min,?_,?_⟩
  · intro he
    apply HasGoodReduction.mk (toIsMinimal := min)
    rw [delta,dyadic_unit,res]
    exact pow_ne_zero _ (fun hv => he ((ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp hv))
  · intro he
    apply HasMultiplicativeReduction.mk (toIsMinimal := min) _ unit
    rw [delta,dyadic_nonunit,res]
    simp [(ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mpr he]

/-- Any integral equation over Q₂ with discriminant indivisible by 2^12
is already minimal. An improving change would divide the discriminant by
at least 2^12. -/
theorem minimal_of_dyadic_discriminant (W : WeierstrassCurve ℚ_[2]) [W.IsIntegral ℤ_[2]]
    (D : ℤ) (hD : W.Δ = (D : ℚ_[2])) (h12 : ¬ (2 : ℤ)^12 ∣ D) : W.IsMinimal ℤ_[2] := by
  have thresh : (2:ℝ)^(-(12:ℤ)) < ‖W.Δ‖ := by
    rw [hD]
    exact lt_of_not_ge (fun h => h12 ((Padic.norm_int_le_pow_iff_dvd D 12).mp h))
  constructor
  constructor
  · simpa only [one_smul] using (inferInstance : W.IsIntegral ℤ_[2])
  intro C hC hval
  let : (C • W).IsIntegral ℤ_[2] := hC
  obtain ⟨d,hd⟩ := Δ_integral_of_isIntegral ℤ_[2] (C • W)
  have bounded : ‖(C • W).Δ‖ ≤ 1 := hd ▸ d.property
  let z : ℚ_[2] := ↑C.u⁻¹
  have zint : ‖z‖ ≤ 1 := by
    by_contra! h
    have zne : z ≠ 0 := Units.ne_zero _
    have zp := Padic.norm_eq_zpow_neg_valuation zne
    have epos : 0 < -z.valuation := by
      by_contra! hn
      rw [zp] at h
      exact h.not_ge (zpow_le_one_of_nonpos₀ (by norm_num) hn)
    have zh : (2:ℝ) ≤ ‖z‖ := by
      rw [zp]
      exact_mod_cast (show (2:ℝ) ≤ 2 ^ (-z.valuation) by
        simpa using zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ))
          (show (1:ℤ) ≤ -z.valuation by omega))
    rw [variableChange_Δ,norm_mul,norm_pow] at bounded
    change ‖z‖^12 * ‖W.Δ‖ ≤ 1 at bounded
    have zlarge := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) zh 12
    norm_num at zlarge thresh
    nlinarith [mul_le_mul_of_nonneg_right zlarge (norm_nonneg W.Δ)]
  let u : ℤ_[2] := ⟨z,zint⟩
  let v := valuation ℚ_[2] (maximalIdeal ℤ_[2])
  have hu : v z ≤ 1 := valuation_le_one _ u
  have hu12 : v z ^ 12 ≤ 1 := pow_le_one₀ zero_le hu
  simp only [one_smul]
  apply Subtype.coe_le_coe.mp
  rw [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral,variableChange_Δ]
  change v _ ≤ v _
  rw [map_mul,map_pow]
  simpa only [one_mul,mul_one,mul_comm (v W.Δ)] using mul_le_mul_right hu12 (v W.Δ)

/-- The valuation-three even term yields additive reduction at two.
This model's discriminant has exact valuation ten. -/
theorem frey_three_dyadic_additive (a v : ℤ) (ha : Odd a) (hv : Odd v) :
    (freyModel (a : ℚ_[2]) ((8*v : ℤ) : ℚ_[2])).HasAdditiveReduction ℤ_[2] := by
  let E := freyModel (a : ℚ_[2]) ((8*v : ℤ) : ℚ_[2])
  have lift8 : ((8 : ℤ_[2]) : ℚ_[2]) = 8 := by
    change algebraMap ℤ_[2] ℚ_[2] (8 : ℤ_[2]) = 8
    exact map_ofNat _ 8
  let : E.IsIntegral ℤ_[2] := ⟨⟨freyModel (a : ℤ_[2]) ((8*v : ℤ) : ℤ_[2]), by
    ext <;> simp [E, freyModel, baseChange,lift8]⟩⟩
  let w : ℤ := a*v*(a+8*v)
  have hw : Odd w := by
    dsimp [w]
    exact (ha.mul hv).mul (ha.add_even (show Even (8*v) from ⟨4*v,by ring⟩))
  have disc : E.Δ = ((1024*w^2 : ℤ) : ℚ_[2]) := by
    rw [show E.Δ = _ from (frey_invariants _ _).2]
    dsimp [w]
    push_cast
    ring
  have no12 : ¬ (2:ℤ)^12 ∣ 1024*w^2 := by
    rintro ⟨k,hk⟩
    norm_num at hk
    have h2 : (2:ℤ) ∣ w^2 := ⟨2*k,by linarith⟩
    have hwdvd := Int.prime_two.dvd_of_dvd_pow h2
    obtain ⟨b,hb⟩ := hw
    omega
  have min := minimal_of_dyadic_discriminant E _ disc no12
  have c4 : E.c₄ = ((16*(a^2+a*(8*v)+(8*v)^2) : ℤ) : ℚ_[2]) := by
    simpa [E] using (frey_invariants (a : ℚ_[2]) ((8*v : ℤ) : ℚ_[2])).1
  change E.HasAdditiveReduction ℤ_[2]
  apply HasAdditiveReduction.mk (toIsMinimal := min)
  · rw [disc,dyadic_nonunit]
    simp [show (1024 : ZMod 2) = 0 by decide]
  · rw [c4,dyadic_nonunit]
    simp [show (16 : ZMod 2) = 0 by decide]

end BealLayers

namespace BealLayers

/-- Rotate the signed sum X+Y-Z=0 so the even term is in the second
position, and allow simultaneous negation. -/
def FreyOrientation (X Y Z A B : ℤ) : Prop :=
  ∃ s : ℤ, (s=1 ∨ s = -1) ∧
    ((A=s*X ∧ B=s*Y) ∨ (A=s*Y ∧ B=s*X) ∨ (A=s*X ∧ B= -(s*Z)))

/-- The sign and position can be chosen uniformly for primitive marked
terms with exponents at least three. -/
theorem frey_orient_marked_terms {a b c i j r : ℕ} (cop : a.Coprime b)
    (eqn : a^i + b^j = c^r) (hi : 3 ≤ i) (hj : 3 ≤ j) (hr : 3 ≤ r) :
    let X : ℤ := a ^ i
    let Y : ℤ := b ^ j
    let Z : ℤ := c ^ r
    ∃ A B : ℤ, FreyOrientation X Y Z A B ∧ (4:ℤ) ∣ A+1 ∧ (8:ℤ) ∣ B := by
  dsimp only
  have eight {n e : ℕ} (he : 3 ≤ e) (hn : 2 ∣ n) : (8:ℤ) ∣ (n : ℤ)^e := by
    have hd : 2^3 ∣ n^e := (pow_dvd_pow_of_dvd hn 3).trans (pow_dvd_pow n he)
    exact_mod_cast hd
  have orient (U : ℤ) (ho : Odd U) : ∃ s : ℤ, (s=1 ∨ s = -1) ∧ 4 ∣ s*U+1 := by
    by_cases h : (4:ℤ) ∣ U+1
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    · refine ⟨-1,Or.inr rfl,?_⟩
      obtain ⟨k,hk⟩ := ho
      omega
  have liftodd {n : ℕ} (hn : ¬ 2 ∣ n) (e : ℕ) : Odd ((n:ℤ)^e) := by
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp (fun he => hn (even_iff_two_dvd.mp he))
    have hnZ : Odd (n:ℤ) := ⟨k,by exact_mod_cast hk⟩
    exact hnZ.pow
  by_cases hb : 2 ∣ b
  · have ha : ¬ 2 ∣ a := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) h hb) cop
    obtain ⟨s,hs,hs4⟩ := orient _ (liftodd ha i)
    exact ⟨s*(a:ℤ)^i,s*(b:ℤ)^j,⟨s,hs,Or.inl ⟨rfl,rfl⟩⟩,hs4,dvd_mul_of_dvd_right (eight hj hb) _⟩
  by_cases ha : 2 ∣ a
  · obtain ⟨s,hs,hs4⟩ := orient _ (liftodd hb j)
    exact ⟨s*(b:ℤ)^j,s*(a:ℤ)^i,⟨s,hs,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,hs4,dvd_mul_of_dvd_right (eight hi ha) _⟩
  · obtain ⟨s,hs,hs4⟩ := orient _ (liftodd ha i)
    have hc : 2 ∣ c := by
      apply Nat.prime_two.dvd_of_dvd_pow (n := r)
      rw [← eqn]
      have hao := (Nat.not_even_iff_odd.mp (fun he => ha (even_iff_two_dvd.mp he))).pow (n := i)
      have hbo := (Nat.not_even_iff_odd.mp (fun he => hb (even_iff_two_dvd.mp he))).pow (n := j)
      exact even_iff_two_dvd.mp (hao.add_odd hbo)
    exact ⟨s*(a:ℤ)^i,-(s*(c:ℤ)^r),⟨s,hs,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩,
      hs4,dvd_neg.mpr (dvd_mul_of_dvd_right (eight hr hc) _)⟩

/-- This orientation preserves the discriminant and c₄, and therefore j. -/
theorem frey_orientation_invariants {X Y Z A B : ℤ} (h : X+Y=Z) (ho : FreyOrientation X Y Z A B) :
    (freyModel A B).c₄ = (freyModel X Y).c₄ ∧ (freyModel A B).Δ = (freyModel X Y).Δ := by
  rw [(frey_invariants A B).1,(frey_invariants X Y).1,(frey_invariants A B).2,(frey_invariants X Y).2]
  obtain ⟨s,hs,coords⟩ := ho
  subst Z
  rcases hs with rfl | rfl <;>
    rcases coords with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;> ring

end BealLayers

namespace BealLayers

/-- The three arithmetic conditions in the multiplicative-reduction
unramifiedness criterion for an integral Weierstrass model and ℓ-torsion.
The Galois representation implication belongs to the separate FLT library. -/
def multiplicativeUnramifiedInput (W : WeierstrassCurve ℤ) (ℓ q : ℕ) : Prop :=
  (q : ℤ) ∣ W.Δ ∧ ¬ (q : ℤ) ∣ W.c₄ ∧ ℓ ∣ padicValInt q W.Δ

/-- The quadratic invariant is primitive with the product of the three marks. -/
theorem frey_quadratic_coprime {x y : ℕ} (hc : x.Coprime y) :
    (x*y*(x+y)).Coprime (x^2 + x*y + y^2) := by
  by_contra h
  obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have denied (hx : p ∣ x) (hy : p ∣ y) :=
    (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hx hy) hc
  have aux : x^2 + x*y + y^2 = x*(x+y)+y^2 := by ring
  rw [aux] at he
  rcases hp.dvd_mul.mp hd with hxy | hsum
  · rcases hp.dvd_mul.mp hxy with hx | hy
    · exact denied hx (hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right
        (dvd_mul_of_dvd_left hx _)).mpr he))
    · have hprod := (Nat.dvd_add_iff_left (dvd_pow hy two_ne_zero)).mpr he
      rcases hp.dvd_mul.mp hprod with hx | hs
      · exact denied hx hy
      · exact denied ((Nat.dvd_add_iff_left hy).mpr hs) hy
  · have hy := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hsum _)).mpr he)
    exact denied ((Nat.dvd_add_iff_left hy).mpr hsum) hy

/-- For any odd prime dividing precisely one base, the corresponding
exponent divides the valuation of the discriminant. At that prime the other
two integral tests in the residual unramifiedness criterion hold as well. -/
theorem marked_residual_inputs {a b c i j r q : ℕ} [hq' : Fact q.Prime]
    (hq₂ : q ≠ 2) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hi : 0 < i) (hj : 0 < j) (hr : 0 < r)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (eqn : a^i+b^j=c^r) :
    let W := freyModel ((a : ℤ)^i) ((b : ℤ)^j)
    W.Δ ≠ 0 ∧
      (¬ q ∣ a*b*c → ¬ (q : ℤ) ∣ W.Δ) ∧
      (q ∣ a → multiplicativeUnramifiedInput W i q) ∧
      (q ∣ b → multiplicativeUnramifiedInput W j q) ∧
      (q ∣ c → multiplicativeUnramifiedInput W r q) := by
  let W := freyModel ((a : ℤ)^i) ((b : ℤ)^j)
  change W.Δ ≠ 0 ∧ _
  let X := a^i
  let Y := b^j
  let Z := c^r
  have sum : X+Y=Z := eqn
  have delta : W.Δ = ((16*(X*Y*Z)^2 : ℕ) : ℤ) := by
    rw [show W.Δ = _ from (frey_invariants _ _).2, ← sum]
    simp [X,Y]
  have c4 : W.c₄ = ((16*(X^2+X*Y+Y^2) : ℕ) : ℤ) := by
    simpa [X,Y] using (frey_invariants ((a : ℤ)^i) ((b : ℤ)^j)).1
  have hq := hq'.out
  have h16 : ¬ q ∣ 16 := fun h => hq₂ ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    (hq.dvd_of_dvd_pow (show q ∣ 2^4 by exact h)))
  have no {m n : ℕ} (co : m.Coprime n) (hm : q ∣ m) : ¬ q ∣ n :=
    fun hn => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hm hn) co
  have vzero {m n : ℕ} (co : m.Coprime n) (hm : q ∣ m) : padicValNat q n = 0 :=
    padicValNat.eq_zero_of_not_dvd (no co hm)
  have Xpos : 0 < X := pow_pos ha _
  have Ypos : 0 < Y := pow_pos hb _
  have Zpos : 0 < Z := pow_pos hc _
  have val : padicValInt q W.Δ = 2*(i*padicValNat q a+j*padicValNat q b+r*padicValNat q c) := by
    rw [delta,padicValInt.of_nat,padicValNat.mul (by decide) (by positivity),
      padicValNat.eq_zero_of_not_dvd h16,zero_add,padicValNat.pow,
      padicValNat.mul (by positivity) Zpos.ne', padicValNat.mul Xpos.ne' Ypos.ne']
    simp [X,Y,Z,padicValNat.pow]
  have multiple {m : ℕ} (hd : q ∣ X*Y*Z) (hv : m ∣ padicValInt q W.Δ) :
      multiplicativeUnramifiedInput W m q := by
    refine ⟨?_,?_,hv⟩
    · rw [delta,Int.natCast_dvd_natCast]
      exact dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) _
    · rw [c4,Int.natCast_dvd_natCast]
      intro bad
      have hpoly := (hq.dvd_mul.mp bad).resolve_left h16
      have xy := (hab.pow_left i).pow_right j
      exact (no (frey_quadratic_coprime xy) (sum ▸ hd)) hpoly
  refine ⟨by rw [delta]; positivity,?_,?_,?_,?_⟩
  · rw [delta,Int.natCast_dvd_natCast]
    intro hn h
    have hd := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp h).resolve_left h16)
    rcases hq.dvd_mul.mp hd with hxy | hz
    · rcases hq.dvd_mul.mp hxy with hx | hy
      · exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow hx) _) _)
      · exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow hy) _) _)
    · exact hn (dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow hz) _)
  · intro hd
    apply multiple (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hd hi.ne') _) _)
    simp [val,vzero hab hd,vzero hac hd]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · intro hd
    apply multiple (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hd hj.ne') _) _)
    simp [val,vzero hab.symm hd,vzero hbc hd]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · intro hd
    apply multiple (dvd_mul_of_dvd_right (dvd_pow hd hr.ne') _)
    simp [val,vzero hac.symm hd,vzero hbc.symm hd]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Every odd bad prime in the mixed 3,5,11 case passes the exact arithmetic
test for the residual characteristic of its own term. -/
theorem three_five_eleven_residual_cover {a b c q : ℕ} [hq' : Fact q.Prime]
    (hq₂ : q ≠ 2) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (eqn : a^3+b^5=c^11) :
    let W := freyModel ((a : ℤ)^3) ((b : ℤ)^5)
    (¬ (q : ℤ) ∣ W.Δ) ∨ multiplicativeUnramifiedInput W 3 q ∨
      multiplicativeUnramifiedInput W 5 q ∨ multiplicativeUnramifiedInput W 11 q := by
  obtain ⟨_,good,left,mid,right⟩ := marked_residual_inputs hq₂ ha hb hc
    (by decide : 0<3) (by decide : 0<5) (by decide : 0<11) hab hac hbc eqn
  by_cases bad : q ∣ a*b*c
  · rcases hq'.out.dvd_mul.mp bad with h | h
    · rcases hq'.out.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inl (left h))
      · exact Or.inr (Or.inr (Or.inl (mid h)))
    · exact Or.inr (Or.inr (Or.inr (right h)))
  · exact Or.inl (good bad)

end BealLayers

namespace BealLayers

open WeierstrassCurve

/-- Count the affine solutions and include the identity point. -/
def freyCount {p : ℕ} [Fact p.Prime] (x y : ZMod p) : ℕ :=
  1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun uv => uv.2^2 = uv.1*(uv.1-x)*(uv.1+y))).card

/-- On the good locus, this finite count is exactly the number of points
in the reduction of the Frey cubic. -/
theorem frey_count_correct {p : ℕ} [Fact p.Prime] (x y : ZMod p)
    (h : (freyModel x y).Δ ≠ 0) :
    Nat.card (freyModel x y).toAffine.Point = freyCount x y := by
  let E := freyModel x y
  let : E.IsElliptic := E.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr h)
  have eqn (u v : ZMod p) : E.toAffine.Equation u v ↔ v^2 = u*(u-x)*(u+y) := by
    rw [Affine.equation_iff]
    simp [E,freyModel]
    ring_nf
  let e := (E.toAffine.pointEquiv).trans (Equiv.optionCongr (Equiv.subtypeEquivProp
    (show (fun uv : ZMod p × ZMod p => E.toAffine.Equation uv.1 uv.2) =
      (fun uv => uv.2^2 = uv.1*(uv.1-x)*(uv.1+y)) by
        funext uv; exact propext (eqn uv.1 uv.2))))
  rw [Nat.card_congr e]
  simp [freyCount, Nat.card_eq_fintype_card, Fintype.card_subtype, add_comm]

private theorem frey_good_discriminant {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2)
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y ≠ 0) : (freyModel x y).Δ ≠ 0 := by
  have h16 : (16 : ZMod p) ≠ 0 := by
    change ((16 : ℕ) : ZMod p) ≠ 0
    intro he
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
    exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      (hp.out.dvd_of_dvd_pow (show p ∣ 2^4 from hd)))
  rw [(frey_invariants x y).2]
  exact mul_ne_zero h16 (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hx hy) hs))

/-- At a good prime 3, every fibre of the Frey double cover is a branch
point. In particular the trace of Frobenius is zero. -/
theorem frey_good_trace_three (x y : ZMod 3) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y ≠ 0) :
    (3+1 : ℤ) - Nat.card (freyModel x y).toAffine.Point = 0 := by
  rw [frey_count_correct _ _ (frey_good_discriminant (by decide) hx hy hs)]
  have h : ∀ (u v : ZMod 3), u ≠ 0 → v ≠ 0 → u+v ≠ 0 → freyCount u v = 4 := by decide
  simp [h x y hx hy hs]

/-- All good fibres at 5 have trace 2 or -2. -/
theorem frey_good_trace_five (x y : ZMod 5) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y ≠ 0) :
    let t := (5+1 : ℤ) - Nat.card (freyModel x y).toAffine.Point
    t = -2 ∨ t = 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  rw [frey_count_correct _ _ (frey_good_discriminant (by decide) hx hy hs)]
  have h : ∀ (u v : ZMod 5), u ≠ 0 → v ≠ 0 → u+v ≠ 0 →
      freyCount u v = 8 ∨ freyCount u v = 4 := by decide
  rcases h x y hx hy hs with h | h <;> simp [h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
/-- On the full 11-adic unit locus in the (3,5,11) signature, the
finite-field Frobenius trace is 0 or ±4. -/
theorem frey_good_trace_eleven (a b : ZMod 11) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a^3+b^5 ≠ 0) :
    let t := (11+1 : ℤ) - Nat.card (freyModel (a^3) (b^5)).toAffine.Point
    t = -4 ∨ t = 0 ∨ t = 4 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  dsimp only
  rw [frey_count_correct _ _ (frey_good_discriminant (by decide) (pow_ne_zero _ ha)
    (pow_ne_zero _ hb) hs)]
  have fifth : ∀ (v : ZMod 11), v ≠ 0 → v^5 = 1 ∨ v^5 = -1 := by decide
  have plus : ∀ (u : ZMod 11), u ≠ 0 → u+1 ≠ 0 →
      freyCount u 1 = 16 ∨ freyCount u 1 = 12 ∨ freyCount u 1 = 8 := by decide
  have minus : ∀ (u : ZMod 11), u ≠ 0 → u+(-1) ≠ 0 →
      freyCount u (-1) = 16 ∨ freyCount u (-1) = 12 ∨ freyCount u (-1) = 8 := by decide
  rcases fifth b hb with h | h
  · rw [h] at hs ⊢
    rcases plus _ (pow_ne_zero _ ha) hs with e | e | e <;> simp [e]
  · rw [h] at hs ⊢
    rcases minus _ (pow_ne_zero _ ha) hs with e | e | e <;> simp [e]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
/-- On the fully unit locus at 11 the zero trace is distinguished exactly
by the three harmonic positions of the branch points. -/
theorem frey_trace_eleven_zero_iff (a b : ZMod 11) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a^3+b^5 ≠ 0) :
    let x := a^3
    let y := b^5
    (11+1 : ℤ) - Nat.card (freyModel x y).toAffine.Point = 0 ↔
      (x-y)*(2*x+y)*(x+2*y)=0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  dsimp only
  rw [frey_count_correct _ _ (frey_good_discriminant (by decide) (pow_ne_zero _ ha)
    (pow_ne_zero _ hb) hs)]
  have reduce (u v : ZMod 11) : (11+1 : ℤ) - freyCount u v = 0 ↔ freyCount u v = 12 := by omega
  rw [reduce]
  have fifth : ∀ (v : ZMod 11), v ≠ 0 → v^5 = 1 ∨ v^5 = -1 := by decide
  have plus : ∀ (u : ZMod 11), u ≠ 0 → u+1 ≠ 0 →
      (freyCount u 1 = 12 ↔ (u-1)*(2*u+1)*(u+2*1)=0) := by decide
  have minus : ∀ (u : ZMod 11), u ≠ 0 → u+(-1) ≠ 0 →
      (freyCount u (-1) = 12 ↔ (u-(-1))*(2*u+(-1))*(u+2*(-1))=0) := by decide
  rcases fifth b hb with h | h
  · rw [h] at hs ⊢
    exact plus _ (pow_ne_zero _ ha) hs
  · rw [h] at hs ⊢
    exact minus _ (pow_ne_zero _ ha) hs

end BealLayers

namespace BealLayers

theorem frey_j_formula {K : Type*} [Field K] (x y : K)
    [(freyModel x y).IsElliptic] :
    (freyModel x y).j = (16*(x^2+x*y+y^2))^3 / (16*(x*y*(x+y))^2) := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    (frey_invariants x y).1, (frey_invariants x y).2, div_eq_inv_mul]

/-- The invariant on the conic is the j-invariant of the Frey curve
attached to the two powered terms. -/
theorem conic_invariant_is_frey_j {X Y : ℕ} (hx : 0<X) (hy : 0<Y) :
    let E := freyModel (X:ℚ) (Y:ℚ)
    ∃ ell : E.IsElliptic, @WeierstrassCurve.j ℚ _ E ell =
      legendreInvariant ((X:ℚ)/(X+Y)) := by
  let E := freyModel (X:ℚ) (Y:ℚ)
  let ell : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [(frey_invariants ..).2]; positivity)⟩
  refine ⟨ell,?_⟩
  rw [frey_j_formula,invariant_of_integer_fraction hx hy]
  field_simp
  ring

/-- The repeated-eigenvalue condition on the spectral cubic agrees at
11 with zero Frobenius trace on the good unit locus for (3,5,11). -/
theorem trace_zero_iff_spectral_discriminant_zero (a b : ZMod 11)
    (ha : a ≠ 0) (hb : b ≠ 0) (hz : a^3+b^5 ≠ 0) :
    let x := a^3
    let y := b^5
    (11+1:ℤ)-Nat.card (freyModel x y).toAffine.Point = 0 ↔
      4*(x^2+x*y+y^2)^3-27*(x*y*(x+y))^2=0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  dsimp only
  have trace := frey_trace_eleven_zero_iff a b ha hb hz
  dsimp only at trace
  rw [trace, layer_discriminant_identity, sq_eq_zero_iff]

end BealLayers
