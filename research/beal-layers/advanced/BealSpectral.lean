import Mathlib

/-! The common conic invariant, its spectral inverse and the two gradients on marked power layers. -/

namespace BealLayers

/-- The classical Legendre j-invariant in the coordinate t of the three
branch points 0, 1, infinity. On a conic d*x²+e*y²=f use t=d*x²/f. -/
def legendreInvariant {K : Type*} [Field K] (t : K) : K :=
  256 * (1 - t + t^2)^3 / (t^2 * (1-t)^2)

private theorem invariant_symmetric_form {K : Type*} [Field K] (t : K) :
    legendreInvariant t = 256 * (1-t*(1-t))^3 / (t*(1-t))^2 := by
  unfold legendreInvariant
  ring

/-- On the positive real interval the invariant identifies exactly the
exchange of the two inputs. This controls the fibers across all layers. -/
theorem invariant_fiber_positive {t s : ℝ} (ht : 0 < t) (hT : t < 1)
    (hs : 0 < s) (hS : s < 1) :
    legendreInvariant t = legendreInvariant s ↔ t = s ∨ t+s=1 := by
  have monotone {v w : ℝ} (hv : 0 < v) (hw : w < 1) (hlt : v < w) :
      256*(1-w)^3/w^2 < 256*(1-v)^3/v^2 := by
    have hw0 : 0 < w := hv.trans hlt
    apply (div_lt_div_iff₀ (sq_pos_of_pos hw0) (sq_pos_of_pos hv)).mpr
    gcongr
  let v := t*(1-t)
  let w := s*(1-s)
  have hv : 0 < v := mul_pos ht (sub_pos.mpr hT)
  have hw : 0 < w := mul_pos hs (sub_pos.mpr hS)
  have hv1 : v < 1 := by dsimp [v]; nlinarith [sq_nonneg t]
  have hw1 : w < 1 := by dsimp [w]; nlinarith [sq_nonneg s]
  rw [invariant_symmetric_form, invariant_symmetric_form]
  change 256*(1-v)^3/v^2 = 256*(1-w)^3/w^2 ↔ _
  constructor
  · intro eqn
    have hvw : v = w := by
      rcases lt_trichotomy v w with h|h|h
      · exact False.elim ((monotone hv hw1 h).ne eqn.symm)
      · exact h
      · exact False.elim ((monotone hw hv1 h).ne eqn)
    have factored : (t-s)*(t+s-1)=0 := by dsimp [v,w] at hvw; nlinarith
    rcases mul_eq_zero.mp factored with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl|h)
    · rfl
    · have hvw : v = w := by dsimp [v,w]; rw [show s = 1-t by linarith]; ring
      rw [hvw]

theorem invariant_mordell_identity {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (hT : t ≠ 1) :
    legendreInvariant t - 1728 = (8*(1+t)*(2-t)*(1-2*t)/(t*(1-t)))^2 := by
  have h : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm hT)
  unfold legendreInvariant
  field_simp
  ring

/-- For a positive primitive power fraction, a stationary Legendre value
would have to correspond to the ratio 1/2. -/
theorem invariant_derivative {t : ℝ} (ht : 0 < t) (hT : t < 1) :
    HasDerivAt (fun s : ℝ => legendreInvariant s)
      (256*(1-t+t^2)^2*(2*t-1)*(1+t)*(2-t)/(t*(1-t))^3) t := by
  unfold legendreInvariant
  have ht0 := ht.ne'
  have hT0 : 1 - t ≠ 0 := (sub_pos.mpr hT).ne'
  convert! ((((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add
    ((hasDerivAt_id t).pow 2)).pow 3).const_mul 256).div
    (((hasDerivAt_id t).pow 2).mul (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow 2))
    (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hT0))) using 1
  dsimp
  field_simp
  ring

theorem invariant_critical_iff {t : ℝ} (ht : 0 < t) (hT : t < 1) :
    deriv (fun s : ℝ => legendreInvariant s) t = 0 ↔ t = 1/2 := by
  rw [(invariant_derivative ht hT).deriv]
  have h : 0 < 1 - t + t^2 := by nlinarith [sq_nonneg t]
  have ha : 0 < 1+t := by linarith
  have hb : 0 < 2-t := by linarith
  have hc := sub_pos.mpr hT
  constructor
  · intro hz
    have hval : 2*t-1 = 0 := by
      by_contra hn
      exact (div_ne_zero (by positivity) (by positivity)) hz
    linarith
  · intro hs
    rw [hs]
    norm_num

theorem primitive_mark_is_not_critical {a b c i j r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 2 ≤ c) (hr : 2 ≤ r)
    (hab : a.Coprime b) (he : a^i + b^j = c^r) :
    deriv (fun s : ℝ => legendreInvariant s) ((a^i : ℕ) / (c^r : ℝ)) ≠ 0 := by
  have hU := Nat.pow_pos (n := i) ha
  have hV := Nat.pow_pos (n := j) hb
  have hlt : a^i < c^r := by omega
  have hW : 0 < (c:ℝ)^r := by positivity
  have hT : (a^i : ℕ) / (c^r : ℝ) < 1 := by
    apply (div_lt_one hW).mpr
    exact_mod_cast hlt
  intro critical
  have half := (invariant_critical_iff (div_pos (by exact_mod_cast hU) hW) hT).mp critical
  have doubled : 2 * a^i = c^r := by
    have hreal := (div_eq_div_iff hW.ne' (by norm_num : (2:ℝ) ≠ 0)).mp half
    exact_mod_cast (by linarith : (2:ℝ)*(a^i : ℕ) = (c:ℝ)^r)
  have huv : a^i = b^j := by omega
  have cop := (hab.pow_left i).pow_right j
  rw [← huv, Nat.coprime_self] at cop
  have h4 : 4 ≤ c^r := by
    calc
      4 = 2^2 := by decide
      _ ≤ c^2 := Nat.pow_le_pow_left hc _
      _ ≤ c^r := Nat.pow_le_pow_right (by omega) hr
  omega

/-- The numerator of the cubic invariant shares no prime with the three
branch multiplicities. This makes the denominator formula exact. -/
theorem invariant_cubic_coprime {X Y : ℕ} (cop : X.Coprime Y) :
    (X^2+X*Y+Y^2).Coprime (X*Y*(X+Y)) := by
  have hX : (X^2+X*Y+Y^2).Coprime X := by
    rw [show X^2+X*Y+Y^2 = Y^2+X*(X+Y) by ring, Nat.coprime_add_mul_left_left]
    exact cop.symm.pow_left 2
  have hY : (X^2+X*Y+Y^2).Coprime Y := by
    rw [show X^2+X*Y+Y^2 = X^2+Y*(X+Y) by ring, Nat.coprime_add_mul_left_left]
    exact cop.pow_left 2
  have hZ : (X^2+X*Y+Y^2).Coprime (X+Y) := by
    rw [show X^2+X*Y+Y^2 = X^2+(X+Y)*Y by ring, Nat.coprime_add_mul_left_left]
    exact ((Nat.coprime_self_add_right).mpr cop).pow_left 2
  exact (hX.mul_right hY).mul_right hZ

theorem invariant_of_integer_fraction {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    legendreInvariant ((X:ℚ)/(X+Y)) =
      256*((X:ℚ)^2+X*Y+Y^2)^3 / ((X:ℚ)*Y*(X+Y))^2 := by
  have hX' : (X:ℚ) ≠ 0 := by positivity
  have hY' : (Y:ℚ) ≠ 0 := by positivity
  have hZ' : (X:ℚ)+Y ≠ 0 := by positivity
  have ht : 1 - (X:ℚ)/(X+Y) = Y/(X+Y) := by field_simp; ring
  unfold legendreInvariant
  rw [ht]
  field_simp
  ring

/-- At every positive primitive point the only cancellation in j is at 2.
In particular the denominator is a square with an explicit positive root. -/
theorem invariant_reduced_fraction {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (cop : X.Coprime Y) :
    let S := X^2 + X*Y + Y^2
    let P := X*Y*(X+Y)
    let g := Nat.gcd 16 P
    let J := legendreInvariant ((X:ℚ)/(X+Y))
    J.num.natAbs = (16/g)^2*S^3 ∧ J.den = (P/g)^2 := by
  let S := X^2 + X*Y + Y^2
  let P := X*Y*(X+Y)
  let g := Nat.gcd 16 P
  let A := 16/g
  let B := P/g
  have hP : 0 < P := by dsimp [P]; positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left P (by decide)
  have divideA : g ∣ 16 := Nat.gcd_dvd_left _ _
  have divideB : g ∣ P := Nat.gcd_dvd_right _ _
  have mulA : A*g = 16 := Nat.div_mul_cancel divideA
  have mulB : B*g = P := Nat.div_mul_cancel divideB
  have hB : 0 < B := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at mulB
    omega
  have copAB : A.Coprime B := Nat.coprime_div_gcd_div_gcd hg
  have copSB : S.Coprime B := (invariant_cubic_coprime cop).coprime_dvd_right (Nat.div_dvd_of_dvd divideB)
  have hred : (A^2*S^3).Coprime (B^2) := ((copAB.pow_left 2).mul_left (copSB.pow_left 3)).pow_right 2
  have hval : legendreInvariant ((X:ℚ)/(X+Y)) = ((A^2*S^3 : ℕ):ℚ)/(B^2 : ℕ) := by
    rw [invariant_of_integer_fraction hX hY]
    have hS : ((S:ℕ):ℚ) = (X:ℚ)^2+X*Y+Y^2 := by dsimp [S]; push_cast; ring
    have hp : ((P:ℕ):ℚ) = (X:ℚ)*Y*(X+Y) := by dsimp [P]; push_cast; ring
    rw [← hS, ← hp, ← mulB]
    push_cast
    have hquot : (A:ℚ)*(g:ℚ) = 16 := by exact_mod_cast mulA
    have h256 : (256:ℚ) = ((A:ℚ)*(g:ℚ))^2 := by rw [hquot]; norm_num
    rw [h256]
    field_simp
  change (legendreInvariant ((X:ℚ)/(X+Y))).num.natAbs = A^2*S^3 ∧
    (legendreInvariant ((X:ℚ)/(X+Y))).den = B^2
  rw [hval]
  have hn := Rat.num_div_eq_of_coprime (a := ((A^2*S^3:ℕ):ℤ)) (b := ((B^2:ℕ):ℤ))
    (by positivity) (by exact hred)
  have hd := Rat.den_div_eq_of_coprime (a := ((A^2*S^3:ℕ):ℤ)) (b := ((B^2:ℕ):ℤ))
    (by positivity) (by exact hred)
  simp only [Int.cast_natCast] at hn hd
  exact ⟨by rw [hn]; rfl, Int.ofNat_inj.mp hd⟩

/-- The same real coordinate and invariant on every positive coefficient
conic are exchanged by swapping the two marked terms. -/
theorem invariant_shared_on_conics {d e f x y : ℝ} (hd : 0 < d) (he : 0 < e)
    (hx : 0 < x) (hy : 0 < y) (cone : d*x^2+e*y^2=f) :
    0 < d*x^2/f ∧ d*x^2/f < 1 ∧
    legendreInvariant (d*x^2/f) = legendreInvariant (e*y^2/f) := by
  have h₁ : 0 < d*x^2 := by positivity
  have h₂ : 0 < e*y^2 := by positivity
  have hf : 0 < f := by linarith
  have hu : d*x^2/f < 1 := (div_lt_one hf).mpr (by linarith)
  have hv : e*y^2/f < 1 := (div_lt_one hf).mpr (by linarith)
  refine ⟨div_pos h₁ hf, hu, (invariant_fiber_positive (div_pos h₁ hf) hu (div_pos h₂ hf) hv).mpr (.inr ?_)⟩
  rw [← add_div, cone, div_self hf.ne']

theorem eight_dvd_branch_product {a b c i j r : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j)
    (hr : 3 ≤ r) (he : a^i+b^j=c^r) : 8 ∣ a^i*b^j*c^r := by
  have divide {n k : ℕ} (hn : Even n) (hk : 3 ≤ k) : 8 ∣ n^k :=
    (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hn) 3).trans (pow_dvd_pow n hk)
  by_cases ha : Even a
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (divide ha hi) _) _
  by_cases hb : Even b
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (divide hb hj) _) _
  have hc : Even c := by
    by_contra h
    have oddC := (Nat.not_even_iff_odd.mp h).pow (n := r)
    have both := ((Nat.not_even_iff_odd.mp ha).pow (n := i)).add_odd
      ((Nat.not_even_iff_odd.mp hb).pow (n := j))
    exact (Nat.not_even_iff_odd.mpr oddC) (he ▸ both)
  exact dvd_mul_of_dvd_right (divide hc hr) _

/-- The reduced j-invariant determines the cubic coefficients and hence the
unordered pair of inputs across all primitive exponent layers. For Beal
exponents, the power of two canceled in j is detected by numerator parity. -/
theorem invariant_recovers_cubic {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (cop : X.Coprime Y)
    (h8 : 8 ∣ X*Y*(X+Y)) :
    let J := legendreInvariant ((X:ℚ)/(X+Y))
    let g := if Even J.num.natAbs then 8 else 16
    Nat.sqrt J.den * g = X*Y*(X+Y) ∧
      Nat.nthRoot 3 (J.num.natAbs / (16/g)^2) = X^2+X*Y+Y^2 := by
  let S := X^2 + X*Y + Y^2
  let P := X*Y*(X+Y)
  let g := Nat.gcd 16 P
  let J := legendreInvariant ((X:ℚ)/(X+Y))
  have hP : 0 < P := by dsimp [P]; positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left P (by decide)
  have hg16 : g ∣ 16 := Nat.gcd_dvd_left _ _
  have hPg : g ∣ P := Nat.gcd_dvd_right _ _
  have h8g : 8 ∣ g := Nat.dvd_gcd (by decide) h8
  have bound := Nat.le_of_dvd (by decide : 0 < 16) hg16
  have hcase : g = 8 ∨ g = 16 := by omega
  have hodd : ¬ Even S := by
    intro h
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp h)
      ((by decide : 2 ∣ 8).trans h8) (invariant_cubic_coprime cop)
  obtain ⟨hn,hd⟩ := invariant_reduced_fraction hX hY cop
  change J.num.natAbs = (16/g)^2*S^3 at hn
  change J.den = (P/g)^2 at hd
  have actual : (if Even J.num.natAbs then 8 else 16 : ℕ) = g := by
    rw [hn]
    rcases hcase with hg8 | hg16
    · rw [hg8]
      norm_num
    · rw [hg16]
      simp
      exact (Nat.not_even_iff_odd.mp hodd).pow
  change Nat.sqrt J.den * (if Even J.num.natAbs then 8 else 16) = P ∧ _
  rw [actual, hd, Nat.sqrt_eq', Nat.div_mul_cancel hPg]
  refine ⟨rfl, ?_⟩
  change Nat.nthRoot 3 (J.num.natAbs / (16/g)^2) = S
  rw [hn, Nat.mul_div_cancel_left _ (by rcases hcase with h|h <;> rw [h] <;> decide),
    Nat.nthRoot_pow (by decide : 3 ≠ 0)]

theorem invariant_not_integral {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (cop : X.Coprime Y)
    (hlarge : 16 < X*Y*(X+Y)) : 1 < (legendreInvariant ((X:ℚ)/(X+Y))).den := by
  let P := X*Y*(X+Y)
  let g := Nat.gcd 16 P
  have hg16 : g ≤ 16 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _)
  have mul : (P/g)*g=P := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hb : 1 < P/g := by
    by_contra! h
    have := Nat.mul_le_mul_right g h
    change 16 < P at hlarge
    omega
  rw [(invariant_reduced_fraction hX hY cop).2]
  exact one_lt_pow₀ hb (by decide)

end BealLayers

namespace BealLayers

/-- The companion matrix of the cubic with roots X+Y, -X and -Y. -/
def layerCompanion {K : Type*} [CommRing K] (S P : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, P; 1, 0, S; 0, 1, 0]

def layerVector {K : Type*} [CommRing K] (S t : K) : Fin 3 → K :=
  ![t^2-S, t, 1]

theorem layer_characteristic_identity {K : Type*} [CommRing K] (X Y t : K) :
    t^3-(X^2+X*Y+Y^2)*t-X*Y*(X+Y) = (t-(X+Y))*(t+X)*(t+Y) := by ring

theorem companion_characteristic_polynomial {K : Type*} [CommRing K] (S P : K) :
    (layerCompanion S P).charpoly = Polynomial.X^3 - Polynomial.C S*Polynomial.X - Polynomial.C P := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, layerCompanion, Matrix.sub_apply]
  ring

theorem layer_eigenvector_iff {K : Type*} [CommRing K] (S P t : K) :
    (layerCompanion S P).mulVec (layerVector S t) = t • layerVector S t ↔ t^3-S*t=P := by
  constructor
  · intro h
    have hz := congrFun h 0
    simp [layerCompanion, layerVector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hz
    linear_combination -hz
  · intro h
    ext k
    fin_cases k <;> simp [layerCompanion, layerVector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      first | ring1 | linear_combination -h

theorem layer_vector_nonzero {K : Type*} [CommRing K] [Nontrivial K] (S t : K) :
    layerVector S t ≠ 0 := by
  intro h
  have ht := congrFun h (2 : Fin 3)
  simp [layerVector] at ht

/-- Among the three eigenvalues exactly one is positive: the powered
hypotenuse term. The negative eigenvalues recover the inputs up to order. -/
theorem positive_layer_eigenvalue {X Y t : ℝ} (hX : 0 < X) (hY : 0 < Y) (ht : 0 < t) :
    (layerCompanion (X^2+X*Y+Y^2) (X*Y*(X+Y))).mulVec (layerVector (X^2+X*Y+Y^2) t) =
      t • layerVector (X^2+X*Y+Y^2) t ↔ t = X+Y := by
  rw [layer_eigenvector_iff, ← sub_eq_zero, layer_characteristic_identity]
  have h₁ : t+X ≠ 0 := by positivity
  have h₂ : t+Y ≠ 0 := by positivity
  simp [h₁,h₂,sub_eq_zero]

theorem layer_discriminant_identity {K : Type*} [CommRing K] (X Y : K) :
    4*(X^2+X*Y+Y^2)^3 - 27*(X*Y*(X+Y))^2 =
    ((X-Y)*(2*X+Y)*(X+2*Y))^2 := by ring

end BealLayers

namespace BealLayers

/-- Recover both members of an ordered pair from the leading eigenvalue
and the quadratic coefficient. All square roots are integer square roots. -/
theorem ordered_pair_from_spectrum {X Y : ℕ} (h : X ≤ Y) :
    let S := X^2+X*Y+Y^2
    let Z := X+Y
    let D := Nat.sqrt (4*S-3*Z^2)
    (Z-D)/2 = X ∧ (Z+D)/2 = Y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  dsimp only
  have eqn : 4*(X^2+X*(X+k)+(X+k)^2) = 3*(X+(X+k))^2+k^2 := by ring
  rw [eqn, Nat.add_sub_cancel_left, Nat.sqrt_eq']
  omega

/-- A positive integral root is unique, even if no ordering was imposed on
the two powered terms. -/
theorem positive_natural_root {X Y t : ℕ} (hX : 0<X) (hY : 0<Y) (ht : 0<t) :
    t^3=(X^2+X*Y+Y^2)*t+X*Y*(X+Y) ↔ t=X+Y := by
  constructor
  · intro h
    have hi : (t:ℤ)^3=((X:ℤ)^2+X*Y+Y^2)*t+X*Y*(X+Y) := by exact_mod_cast h
    have zero : ((t:ℤ)-((X:ℤ)+Y))*(t+X)*(t+Y)=0 := by
      rw [← layer_characteristic_identity]
      linarith
    have h₁ : (t:ℤ)+X ≠ 0 := by positivity
    have h₂ : (t:ℤ)+Y ≠ 0 := by positivity
    simp [h₁,h₂,sub_eq_zero] at zero
    exact_mod_cast zero
  · rintro rfl
    ring

/-- Invert the invariant at every ordered primitive Beal pair. Its
positive integral eigenvalue gives the sum and its remaining coefficients
recover the two inputs separately. -/
theorem invariant_recovers_ordered_terms {X Y : ℕ} (hX : 0<X) (hY : 0<Y)
    (ord : X ≤ Y) (cop : X.Coprime Y) (h8 : 8 ∣ X*Y*(X+Y)) :
    let J := legendreInvariant ((X:ℚ)/(X+Y))
    let g := if Even J.num.natAbs then 8 else 16
    let P := Nat.sqrt J.den * g
    let S := Nat.nthRoot 3 (J.num.natAbs / (16/g)^2)
    ∃! Z : ℕ, 0<Z ∧ Z^3=S*Z+P ∧
      (Z-Nat.sqrt (4*S-3*Z^2))/2=X ∧ (Z+Nat.sqrt (4*S-3*Z^2))/2=Y := by
  obtain ⟨hP,hS⟩ := invariant_recovers_cubic hX hY cop h8
  dsimp only at hP hS ⊢
  rw [hP,hS]
  refine ⟨X+Y, ⟨by omega, by ring, ordered_pair_from_spectrum ord⟩, ?_⟩
  rintro t ⟨ht,eqn,_⟩
  exact (positive_natural_root hX hY ht).mp eqn

end BealLayers

namespace BealLayers

/-- At 3, the primitive cyclotomic norm has valuation at most one. -/
theorem nine_not_dvd_spectral_coefficient {X Y : ℕ} (hc : X.Coprime Y) :
    ¬9 ∣ X^2+X*Y+Y^2 := by
  have table : ∀ u v : ZMod 9, u^2+u*v+v^2=0 → (u=0 ∨ u=3 ∨ u=6) ∧
      (v=0 ∨ v=3 ∨ v=6) := by decide
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  obtain ⟨hx, hy⟩ := table X Y hz
  have divide {n : ℕ} (hr : (n:ZMod 9)=0 ∨ (n:ZMod 9)=3 ∨ (n:ZMod 9)=6) : 3 ∣ n := by
    rcases hr with h | h | h
    · have he := congrArg ZMod.val h
      simp [ZMod.val_natCast] at he
      omega
    · have he := congrArg ZMod.val h
      change (n:ZMod 9).val=3 at he
      rw [ZMod.val_natCast] at he
      omega
    · have he := congrArg ZMod.val h
      change (n:ZMod 9).val=6 at he
      rw [ZMod.val_natCast] at he
      omega
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) (divide hx) (divide hy)) hc

/-- Every unramified prime of the quadratic coefficient splits in the
third cyclotomic field. Every shared 3-power mark forces an additional
power of 3 in its multiplicative group. -/
theorem spectral_prime_order {X Y q k : ℕ}
    (hc : X.Coprime Y) (hq : q.Prime) (hn : q≠3)
    (hd : q ∣ X^2+X*Y+Y^2)
    (mx : ∃ x : ℕ, X=x^(3^k)) (my : ∃ y : ℕ, Y=y^(3^k)) :
    3^(k+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x, ex⟩ := mx
  obtain ⟨y, ey⟩ := my
  have hcP := invariant_cubic_coprime hc
  have nop : ¬q ∣ X*Y*(X+Y) := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hd h) hcP
  have nx : (X:ZMod q)≠0 := fun h =>
    nop (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ _).mp h) _) _)
  have ny : (Y:ZMod q)≠0 := fun h =>
    nop (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ _).mp h) _) _)
  have y0 : (y:ZMod q)≠0 := by
    intro e
    apply ny
    simp [ey,e]
  have x0 : (x:ZMod q)≠0 := by
    intro e
    apply nx
    simp [ex,e]
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have three : (3:ZMod q)≠0 := by
    change ((3:ℕ):ZMod q)≠0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hn ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
  have unequal : (X:ZMod q)≠(Y:ZMod q) := by
    intro e
    rw [e] at hz
    have k0 : (3:ZMod q)*(Y:ZMod q)^2=0 := by linear_combination hz
    exact (mul_ne_zero three (pow_ne_zero _ ny)) k0
  have cube : (X:ZMod q)^3=(Y:ZMod q)^3 := by
    linear_combination ((X:ZMod q)-Y)*hz
  let u := (x:ZMod q)/y
  have ratio : u^(3^k)=(X:ZMod q)/Y := by simp [u,div_pow,ex,ey]
  have notone : u^(3^k)≠1 := by
    intro h
    rw [ratio] at h
    exact unequal ((div_eq_iff ny).mp h |>.trans (one_mul _))
  have one : u^(3^(k+1))=1 := by
    rw [pow_succ, pow_mul, ratio, div_pow, cube, div_self (pow_ne_zero _ ny)]
  have ord : orderOf u=3^(k+1) := orderOf_eq_prime_pow notone one
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero x0 y0)

end BealLayers

namespace BealLayers

/-- The weighted product of the two marked input sizes on one conic. -/
def markedProduct (i j : ℕ) (t : ℝ) : ℝ := t^j * (1-t)^i

theorem marked_product_deriv {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (t : ℝ) :
    HasDerivAt (markedProduct i j)
      (t^(j-1)*(1-t)^(i-1)*((j:ℝ)-((i:ℝ)+j)*t)) t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have d := ((hasDerivAt_id t).pow (n+1)).mul
    (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow (m+1))
  convert! d using 1
  dsimp
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem marked_product_critical {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {t : ℝ} (h0 : 0<t) (h1 : t<1) :
    deriv (markedProduct i j) t=0 ↔ ((i:ℝ)+j)*t=j := by
  rw [(marked_product_deriv hi hj t).deriv]
  have unit : t^(j-1)*(1-t)^(i-1)≠0 := by positivity
  simp [unit,sub_eq_zero,eq_comm]

/-- The unique real critical ray cannot contain two coprime nonunit
perfect powers with their own exponents as weights. -/
theorem coprime_marked_ray_not_stationary {a b i j : ℕ} (ha : 2≤a) (hb : 2≤b)
    (hi : 0 < i) (hj : 0 < j) (hc : a.Coprime b) : i*a^i ≠ j*b^j := by
  intro he
  have co := (hc.pow_left i).pow_right j
  have di : a^i ∣ j := co.dvd_of_dvd_mul_right (he ▸ dvd_mul_left (a^i) i)
  have dj : b^j ∣ i := co.symm.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left (b^j) j)
  have ltbase (n t : ℕ) (hn : 2≤n) : t<n^t :=
    lt_of_lt_of_le (Nat.lt_two_pow_self (n:=t)) (Nat.pow_le_pow_left hn t)
  have li := (ltbase a i ha).trans_le (Nat.le_of_dvd hj di)
  have lj := (ltbase b j hb).trans_le (Nat.le_of_dvd hi dj)
  omega

theorem primitive_weighted_derivative_ne_zero {a b i j : ℕ} (ha : 2≤a) (hb : 2≤b)
    (hi : 0 < i) (hj : 0 < j) (hc : a.Coprime b) :
    deriv (markedProduct i j) (((a^i:ℕ):ℝ)/(a^i+b^j:ℕ)) ≠ 0 := by
  let X := a^i
  let Y := b^j
  have hX : 0<X := Nat.pow_pos (by omega)
  have hY : 0<Y := Nat.pow_pos (by omega)
  have hZ : 0<((X+Y:ℕ):ℝ) := by positivity
  have one : (X:ℝ)/(X+Y:ℕ)<1 := (div_lt_one hZ).mpr (by exact_mod_cast Nat.lt_add_of_pos_right hY)
  intro stationary
  obtain h := (marked_product_critical hi hj (div_pos (by exact_mod_cast hX) hZ) one).mp stationary
  push_cast at h
  field_simp at h
  apply coprime_marked_ray_not_stationary ha hb hi hj hc
  exact_mod_cast (show (i:ℝ)*X=(j:ℝ)*Y by linarith)

end BealLayers

open UniqueFactorizationMonoid

namespace BealLayers

/-- The radical of the powered abc triple is the radical of its bases.
No coprimality between the three bases is needed for this identity. -/
theorem marked_radical {a b c i j r : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hi : 0 < i) (hj : 0 < j) (hr : 0 < r) :
    radical (a^i*b^j*c^r)=radical (a*b*c) := by
  rw [Nat.radical_eq_prod_primeFactors,Nat.radical_eq_prod_primeFactors]
  rw [Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul ha.ne' hb.ne']
  simp [Nat.primeFactors_pow,hi.ne',hj.ne',hr.ne']

/-- A primitive candidate therefore has an abc triple of the exact
signature-dependent minimum quality expressed as an integer inequality. -/
theorem radical_height_bound {a b c i j r : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hi : 0 < i) (hj : 0 < j) (hr : 0 < r) (he : a^i+b^j=c^r) :
    radical (a^i*b^j*c^r)^(i*j*r) < (c^r)^(j*r+i*r+i*j) := by
  have hz := Nat.pow_pos (n:=r) hc
  have hx := Nat.pow_pos (n:=i) ha
  have hy := Nat.pow_pos (n:=j) hb
  have xlt : a^i<c^r := by omega
  have ylt : b^j<c^r := by omega
  have u := Nat.pow_lt_pow_left xlt (Nat.mul_pos hj hr).ne'
  have v := Nat.pow_lt_pow_left ylt (Nat.mul_pos hi hr).ne'
  have bound := Nat.mul_lt_mul_of_lt_of_lt u v
  have up := Nat.mul_lt_mul_of_pos_right bound (Nat.pow_pos (n:=i*j) hz)
  rw [marked_radical ha hb hc hi hj hr]
  calc
    radical (a*b*c)^(i*j*r) ≤ (a*b*c)^(i*j*r) :=
      Nat.pow_le_pow_left (Nat.radical_le_self_iff.mpr (by positivity)) _
    _ = (a^i)^(j*r)*(b^j)^(i*r)*(c^r)^(i*j) := by
      simp only [mul_pow,← pow_mul]
      ring_nf
    _ < (c^r)^(j*r)*(c^r)^(i*r)*(c^r)^(i*j) := up
    _ = (c^r)^(j*r+i*r+i*j) := by rw [pow_add,pow_add]

/-- In the (3,5,11) layer the strict exponent is 103/165.
This corollary uses only powers and integer order. -/
theorem three_five_eleven_height {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (he : a^3+b^5=c^11) : radical (a*b*c)^165<(c^11)^103 := by
  have h := radical_height_bound ha hb hc (by decide : 0<3) (by decide : 0<5)
    (by decide : 0<11) he
  rw [marked_radical ha hb hc (by decide) (by decide) (by decide)] at h
  exact h

end BealLayers
