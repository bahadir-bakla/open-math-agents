import BealSignedCubes

/-! Primitive sums involving cubic and quartic marks. The source of the common Genocchi descent is credited in BealSignedCubes. -/

/- Elementary FLT₃ descent on the even-cube part of x⁴−y⁴=z³. -/

namespace BealLayers

private theorem cube_factor_left {a b z : ℕ} (hc : a.Coprime b) (eq : a*b=z^3) :
    ∃ r : ℕ, a=r^3 := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) eq

/-- The coprime product hk(h²+k²) cannot be a cube: each factor
would be a cube and h²+k² would violate Fermat's theorem for cubes. -/
theorem no_cubic_pythagorean_product {h k z : ℕ} (hp : 0<h) (kp : 0<k)
    (co : h.Coprime k) : h*k*(h^2+k^2)≠z^3 := by
  intro e
  have h1 : h.Coprime (h^2+k^2) := by
    by_contra hh
    obtain ⟨p,pp,p1,p2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,p1,pp.dvd_of_dvd_pow
      ((Nat.dvd_add_iff_right (dvd_pow p1 (by decide : (2:ℕ)≠0))).mpr p2)⟩) co
  have h2 : k.Coprime (h^2+k^2) := by
    by_contra hh
    obtain ⟨p,pp,p1,p2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pp.dvd_of_dvd_pow
      ((Nat.dvd_add_left (dvd_pow p1 (by decide : (2:ℕ)≠0))).mp p2),p1⟩) co
  obtain ⟨A,ha⟩ := cube_factor_left (co.mul_right h1) (show h*(k*(h^2+k^2))=z^3 by rwa [←mul_assoc])
  obtain ⟨B,hb⟩ := cube_factor_left (co.symm.mul_right h2)
    (show k*(h*(h^2+k^2))=z^3 by simpa only [←mul_assoc,mul_comm k h] using e)
  obtain ⟨C,hc⟩ := cube_factor_left (h1.mul_left h2).symm ((mul_comm ..).trans e)
  have a0 : A≠0 := by rintro rfl; simp_all
  have b0 : B≠0 := by rintro rfl; simp_all
  have c0 : C≠0 := by rintro rfl; simp_all
  apply fermatLastTheoremThree (A^2) (B^2) C (pow_ne_zero 2 a0) (pow_ne_zero 2 b0) c0
  rw [←hc,ha,hb]; ring

/-- If the fourth powers have odd coprime bases, their difference
cannot be a nonzero cube. This treats the entire even-cube branch. -/
theorem odd_quartics_no_cubic_difference {a b c : ℕ} (hb : 0<b) (ba : b<a)
    (ao : Odd a) (bo : Odd b) (co : a.Coprime b) : b^4+c^3≠a^4 := by
  intro eqn
  let h := (a-b)/2
  let k := (a+b)/2
  obtain ⟨A,hA⟩ := ao
  obtain ⟨B,hB⟩ := bo
  have bh : b+h=k := by dsimp [h,k]; omega
  have ak : a=h+k := by dsimp [h,k]; omega
  have hp : 0<h := by dsimp [h]; omega
  have kp : 0<k := by omega
  have cp : h.Coprime k := by
    by_contra he
    obtain ⟨p,pp,p1,p2⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    have pb := (Nat.dvd_add_left p1).mp (bh ▸ p2)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,ak ▸ dvd_add p1 p2,pb⟩) co
  have x : c^3=8*(h*k*(h^2+k^2)) := by
    rw [ak,←bh] at eqn
    rw [←bh]; nlinarith only [eqn]
  obtain ⟨t,ht⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2∣c^3 from x ▸ ⟨4*(h*k*(h^2+k^2)),by ring⟩)
  apply no_cubic_pythagorean_product hp kp cp (z:=t)
  rw [ht] at x; nlinarith only [x]

end BealLayers

/- Cubic Gaussian factorization, retaining both square-coordinate constraints. -/

namespace BealLayers.QuarticCubic

private def I : GaussianInt := ⟨0,1⟩

private theorem unit_fourth {u : GaussianInt} (hu : IsUnit u) : u^4=1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) u).mpr hu
  rcases u with ⟨r,s⟩
  change r*r-(-1)*s*s=1 at hn
  have ra : -1≤r ∧ r≤1 := by constructor <;> nlinarith [sq_nonneg s]
  have sa : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith [sq_nonneg r]
  obtain ⟨rl,rh⟩ := ra
  obtain ⟨sl,sh⟩ := sa
  interval_cases r <;> interval_cases s <;> first | decide | norm_num at hn

private theorem gauss_cast_coprime {x y : ℕ} (h : x.Coprime y) : IsCoprime (x:GaussianInt) y := by
  simpa only [map_natCast] using h.isCoprime.map (Int.castRingHom GaussianInt)

theorem quartic_sum_gaussian_parameters {a b c : ℕ} (co : a.Coprime b) (oc : Odd c)
    (eqn : a^4+b^4=c^3) :
    ∃ s t : ℤ, IsCoprime s t ∧
      (a:ℤ)^2=s*(s^2-3*t^2) ∧ (b:ℤ)^2=t*(t^2-3*s^2) := by
  let G : GaussianInt := ⟨(a:ℤ)^2,(b:ℤ)^2⟩
  have sum : G+star G=2*(a:GaussianInt)^2 := by
    ext <;> simp [G,pow_two] <;> ring
  have dif : (G-star G)*(-I)=2*(b:GaussianInt)^2 := by
    ext <;> simp [G,I,pow_two] <;> ring
  have norm : G*star G=(c:GaussianInt)^3 := by
    ext
    · simp [G,pow_succ]
      have e : (a:ℤ)^4+(b:ℤ)^4=(c:ℤ)^3 := by exact_mod_cast eqn
      linear_combination e
    · simp [G,pow_succ]; ring
  have cp : IsRelPrime G (star G) := by
    intro d d1 d2
    have da : d∣2*(a:GaussianInt)^2 := sum ▸ dvd_add d1 d2
    have db : d∣2*(b:GaussianInt)^2 := dif ▸ dvd_mul_of_dvd_left (dvd_sub d1 d2) _
    obtain ⟨U,V,bez⟩ : IsCoprime ((a:GaussianInt)^2) ((b:GaussianInt)^2) :=
      (gauss_cast_coprime co).pow_left.pow_right
    have dd : d∣2 := by
      convert dvd_add (dvd_mul_of_dvd_right da U) (dvd_mul_of_dvd_right db V) using 1
      linear_combination -2*bez
    have d3 : d∣(c:GaussianInt)^3 := norm ▸ dvd_mul_of_dvd_left d1 _
    have cpo : (2:ℕ).Coprime c := Nat.prime_two.coprime_iff_not_dvd.mpr oc.not_two_dvd_nat
    exact (show IsCoprime (2:GaussianInt) ((c:GaussianInt)^3) from (gauss_cast_coprime cpo).pow_right).isUnit_of_dvd' dd d3
  letI := UniqueFactorizationMonoid.toGCDMonoid GaussianInt
  obtain ⟨r,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cp) norm
  have u4 := unit_fourth u.isUnit
  have u9 : (u:GaussianInt)^9=u := by
    rw [show (9:ℕ)=4*2+1 by decide,pow_add,pow_mul,u4]; simp
  let w := r*(u:GaussianInt)^3
  have hw : w^3=G := by dsimp [w]; rw [mul_pow,←pow_mul,u9,hu]
  have wr := congrArg Zsqrtd.re hw
  have wi := congrArg Zsqrtd.im hw
  change (w^3).re=(a:ℤ)^2 at wr
  change (w^3).im=(b:ℤ)^2 at wi
  simp [pow_succ] at wr wi
  have ar : (a:ℤ)^2=w.re*(w.re^2-3*(-w.im)^2) := by linear_combination -wr
  have ai : (b:ℤ)^2=(-w.im)*((-w.im)^2-3*w.re^2) := by linear_combination -wi
  refine ⟨w.re,-w.im,?_,ar,ai⟩
  have hco : IsCoprime ((a:ℤ)^2) ((b:ℤ)^2) := co.isCoprime.pow_left.pow_right
  rw [ar,ai] at hco
  exact hco.of_mul_left_left.of_mul_right_left

end BealLayers.QuarticCubic

/- Split cubic parametrization for the difference of two fourth powers
with odd cubic root. -/

namespace BealLayers.QuarticCubic

theorem quartic_difference_parameters {a b c : ℕ} (ba : b<a) (co : a.Coprime b) (oc : Odd c)
    (eqn : b^4+c^3=a^4) :
    ∃ s t : ℤ, IsCoprime s t ∧
      (a:ℤ)^2=s*(s^2+3*t^2) ∧ (b:ℤ)^2=t*(t^2+3*s^2) := by
  let f := a^2-b^2
  let g := a^2+b^2
  have le := Nat.pow_le_pow_left ba.le 2
  have plus : f+b^2=a^2 := Nat.sub_add_cancel le
  have fac : f*g=c^3 := by
    dsimp [g]; rw [←plus]
    have e := congrArg (fun n:ℕ => n^2) plus
    nlinarith only [eqn,e]
  have oddProd := oc.pow (n:=3)
  rw [←fac] at oddProd
  obtain ⟨fo,go⟩ := Nat.odd_mul.mp oddProd
  have fg : f.Coprime g := by
    by_contra hh
    obtain ⟨p,pp,pf,pg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have p2 : ¬p∣2 := by
      intro p2; have ep := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp p2
      exact go.not_two_dvd_nat (ep ▸ pg)
    have sm : f+g=2*a^2 := by dsimp [g]; omega
    have df : f+2*b^2=g := by dsimp [g]; omega
    have pa := pp.dvd_of_dvd_pow ((pp.dvd_mul.mp (sm ▸ dvd_add pf pg)).resolve_left p2)
    have d' := (Nat.dvd_add_iff_right pf).mpr (df ▸ pg)
    have pb := pp.dvd_of_dvd_pow ((pp.dvd_mul.mp d').resolve_left p2)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pa,pb⟩) co
  obtain ⟨u,uf⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr fg.gcd_eq_one) fac
  obtain ⟨v,vg⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr fg.symm.gcd_eq_one) ((mul_comm ..).trans fac)
  have uo : Odd u := by
    apply Nat.not_even_iff_odd.mp; intro he
    exact fo.not_two_dvd_nat (uf ▸ dvd_pow (even_iff_two_dvd.mp he) (by decide))
  have vo : Odd v := by
    apply Nat.not_even_iff_odd.mp; intro he
    exact go.not_two_dvd_nat (vg ▸ dvd_pow (even_iff_two_dvd.mp he) (by decide))
  let s : ℤ := ((v:ℤ)+u)/2
  let t : ℤ := ((v:ℤ)-u)/2
  obtain ⟨U,hU⟩ := uo
  obtain ⟨V,hV⟩ := vo
  have vs : (v:ℤ)=s+t := by dsimp [s,t]; omega
  have us : (u:ℤ)=s-t := by dsimp [s,t]; omega
  have e1 : (u:ℤ)^3+(b:ℤ)^2=(a:ℤ)^2 := by exact_mod_cast (uf ▸ plus)
  have e2 : (a:ℤ)^2+(b:ℤ)^2=(v:ℤ)^3 := by exact_mod_cast vg
  rw [us] at e1; rw [vs] at e2
  have ar : (a:ℤ)^2=s*(s^2+3*t^2) := by nlinarith only [e1,e2]
  have br : (b:ℤ)^2=t*(t^2+3*s^2) := by nlinarith only [e1,e2]
  refine ⟨s,t,?_,ar,br⟩
  have cp : IsCoprime ((a:ℤ)^2) ((b:ℤ)^2) := co.isCoprime.pow_left.pow_right
  rw [ar,br] at cp
  exact cp.of_mul_left_left.of_mul_right_left

end BealLayers.QuarticCubic

/- Simultaneous square constraints in the two cubic parametrizations.
The integer e is -1 on a sum of quartics, and +1 on their difference. -/

namespace BealLayers.QuarticCubic

private theorem coprime_three {s : ℤ} (h : ¬3∣s) : IsCoprime s 3 := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.Coprime.symm
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro h3
  exact h (Int.natAbs_dvd_natAbs.mp h3)

private theorem one_mod_three {s : ℤ} (h : ¬3∣s) : (s:ZMod 3)^2=1 :=
  (by decide : ∀ a : ZMod 3, a≠0 → a^2=1) _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)

private theorem square_pair {a b x : ℤ} (co : IsCoprime a b) (eq : a*b=x^2)
    (x0 : x≠0) (bm : (b:ZMod 3)=1) : ∃ α β : ℤ, a=α^2 ∧ b=β^2 := by
  obtain ⟨β,bb|bb⟩ := Int.sq_of_isCoprime co.symm ((mul_comm ..).trans eq)
  · obtain ⟨α,aa|aa⟩ := Int.sq_of_isCoprime co eq
    · exact ⟨α,β,aa,bb⟩
    · rw [aa,bb] at eq
      have h := mul_nonneg (sq_nonneg α) (sq_nonneg β)
      nlinarith only [eq,h,sq_pos_of_ne_zero x0]
  · rw [bb] at bm; push_cast at bm
    exact False.elim ((by decide : ∀ a : ZMod 3, -a^2≠1) _ bm)

private theorem clean_factor {x s t e : ℤ} (es : e=1 ∨ e= -1) (s3 : ¬3∣s)
    (cop : IsCoprime s t) (eqn : x^2=s*(s^2+3*e*t^2)) (x0 : x≠0) :
    ∃ α β : ℤ, s=α^2 ∧ s^2+3*e*t^2=β^2 := by
  have ce : IsCoprime s e := by refine ⟨0,e,?_⟩; rcases es with rfl|rfl <;> norm_num
  have cf : IsCoprime s (s^2+3*e*t^2) := by
    have co : IsCoprime s (3*e*t^2) := ((coprime_three s3).mul_right ce).mul_right cop.pow_right
    simpa [pow_two] using co.mul_add_left_right s
  apply square_pair cf eqn.symm x0
  push_cast
  rw [one_mod_three s3,show (3:ZMod 3)=0 by decide]; ring

private theorem no_even_parameter {α t β e : ℤ} (ae : Even α) (tod : Odd t) (es : e=1 ∨ e= -1) :
    α^4+3*e*t^2≠β^2 := by
  intro h
  obtain ⟨i,hi⟩ := even_iff_two_dvd.mp ae
  obtain ⟨j,hj⟩ := tod
  rw [hi,hj] at h
  have he := congrArg (fun n : ℤ => (n:ZMod 8)) h
  push_cast at he
  rcases es with rfl|rfl
  · exact (by decide : ∀ i j b : ZMod 8, (2*i)^4+3*1*(2*j+1)^2≠b^2) _ _ _ he
  · exact (by decide : ∀ i j b : ZMod 8, (2*i)^4+3*(-1)*(2*j+1)^2≠b^2) _ _ _ he

private theorem square_root_even {a s : ℤ} (ev : Even s) (eq : s=a^2) : Even a := by
  rcases Int.even_or_odd a with h|h
  · exact h
  · exact False.elim ((Int.not_even_iff_odd.mpr (h.pow (n:=2))) (eq ▸ ev))

private theorem no_two_common {x y : ℤ} (cop : IsCoprime x y) (xe : Even x) (ye : Even y) : False :=
  (by decide : ¬IsUnit (2:ℤ)) (cop.isUnit_of_dvd' (even_iff_two_dvd.mp xe) (even_iff_two_dvd.mp ye))

private theorem even_coord {s t e x : ℤ} (so : Odd s) (tod : Odd t) (es : e=1 ∨ e= -1)
    (eqn : x^2=s*(s^2+3*e*t^2)) : Even x := by
  obtain ⟨p,hp⟩ := so
  obtain ⟨q,hq⟩ := tod
  have h := congrArg (fun n : ℤ => (n:ZMod 2)) eqn
  rw [hp,hq] at h
  apply even_iff_two_dvd.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  rcases es with rfl|rfl <;> push_cast at h
  · exact (by decide : ∀ a p q : ZMod 2, a^2=(2*p+1)*((2*p+1)^2+3*1*(2*q+1)^2) → a=0) _ _ _ h
  · exact (by decide : ∀ a p q : ZMod 2, a^2=(2*p+1)*((2*p+1)^2+3*(-1)*(2*q+1)^2) → a=0) _ _ _ h

set_option maxHeartbeats 1400000 in
private theorem ordered_square_constraints {s t x y e : ℤ} (xe : x≠0) (ye : y≠0)
    (cc : IsCoprime x y) (co : IsCoprime s t) (s3 : ¬3∣s) (es : e=1 ∨ e= -1)
    (eqx : x^2=s*(s^2+3*e*t^2)) (eqy : y^2=t*(t^2+3*e*s^2)) :
    ∃ α γ β δ : ℤ, α≠0 ∧ γ≠0 ∧ IsCoprime α γ ∧ ¬3∣α ∧ Odd α ∧ Even γ ∧
      β^2=α^4+27*e*γ^4 ∧ δ^2=α^4+3*e*γ^4 := by
  obtain ⟨α,β,asq,bsq⟩ := clean_factor es s3 co eqx xe
  have so : Odd s := by
    rcases Int.even_or_odd s with se|so
    · have tod : Odd t := (Int.even_or_odd t).resolve_left (no_two_common co se)
      apply False.elim (no_even_parameter (square_root_even se asq) tod es (β:=β) ?_)
      rw [asq] at bsq; linear_combination bsq
    · exact so
  have te : Even t := (Int.even_or_odd t).resolve_right (fun tod =>
    no_two_common cc (even_coord so tod es eqx) (even_coord tod so es eqy))
  have td : 3∣t := by
    by_contra neg
    obtain ⟨a,b,aa,bb⟩ := clean_factor es neg co.symm eqy ye
    apply no_even_parameter (square_root_even te aa) so es (β:=b)
    rw [aa] at bb; linear_combination bb
  obtain ⟨k,hk⟩ := td
  have ee : e^2=1 := by rcases es with rfl|rfl <;> norm_num
  have ks : IsCoprime k s := co.symm.of_isCoprime_of_dvd_left (hk ▸ dvd_mul_left _ _)
  have fk : IsCoprime k (s^2+3*e*k^2) := by
    have cp : IsCoprime k (s^2) := ks.pow_right
    rw [show s^2+3*e*k^2=s^2+k*(3*e*k) by ring]
    exact cp.add_mul_left_right (3*e*k)
  have cp : IsCoprime (e*k) (s^2+3*e*k^2) := by
    rcases es with rfl|rfl
    · simpa using fk
    · simpa using fk.neg_left
  have yd : 3∣y := (show Prime (3:ℤ) by decide).dvd_of_dvd_pow (n:=2)
    (eqy ▸ dvd_mul_of_dvd_left ⟨k,hk⟩ _)
  obtain ⟨w,wy⟩ := yd
  have w0 : w≠0 := by rintro rfl; simp_all
  have eq : (e*k)*(s^2+3*e*k^2)=w^2 := by
    rw [wy,hk] at eqy
    nlinarith only [eqy,congrArg (fun z : ℤ => 27*k^3*z) ee]
  obtain ⟨γ,δ,gsq,dsq⟩ := square_pair cp eq w0 (by push_cast; rw [one_mod_three s3,show (3:ZMod 3)=0 by decide]; ring)
  have kg : k=e*γ^2 := by linear_combination -k*ee+e*gsq
  have a0 : α≠0 := by rintro rfl; simp_all
  have g0 : γ≠0 := by rintro rfl; simp_all
  have ag : IsCoprime α γ := co.of_isCoprime_of_dvd_left (asq ▸ ⟨α,by ring⟩)
    |>.of_isCoprime_of_dvd_right (show γ∣t from ⟨3*e*γ,by rw [hk,kg]; ring⟩)
  have an3 : ¬3∣α := fun h => s3 (asq ▸ dvd_pow h (by decide))
  have ao : Odd α := (Int.even_or_odd α).resolve_left (fun he => (Int.not_even_iff_odd.mpr so) (asq ▸ he.pow_of_ne_zero (by decide)))
  have ge : Even γ := by
    rcases Int.even_or_odd γ with ge|go
    · exact ge
    · have eodd : Odd e := by rcases es with rfl|rfl <;> decide
      exact False.elim ((Int.not_even_iff_odd.mpr ((by decide : Odd (3:ℤ)).mul (eodd.mul (go.pow (n:=2))))) (by simpa [hk,kg,mul_assoc] using te))
  refine ⟨α,γ,β,δ,a0,g0,ag,an3,ao,ge,?_,?_⟩
  · rw [asq,hk,kg] at bsq
    linear_combination -bsq+27*e*γ^4*ee
  · rw [asq,kg] at dsq
    linear_combination -dsq+3*e*γ^4*ee

/-- Both nonzero square coordinates in a primitive cubic
parametrization force simultaneous primitive quartic-square conditions. -/
theorem square_constraints {s t x y e : ℤ} (xe : x≠0) (ye : y≠0)
    (cc : IsCoprime x y) (co : IsCoprime s t) (es : e=1 ∨ e= -1)
    (eqx : x^2=s*(s^2+3*e*t^2)) (eqy : y^2=t*(t^2+3*e*s^2)) :
    ∃ α γ β δ : ℤ, α≠0 ∧ γ≠0 ∧ IsCoprime α γ ∧ ¬3∣α ∧ Odd α ∧ Even γ ∧
      β^2=α^4+27*e*γ^4 ∧ δ^2=α^4+3*e*γ^4 := by
  by_cases ns : 3∣s
  · have nt : ¬3∣t := fun h => (by decide : ¬IsUnit (3:ℤ)) (co.isUnit_of_dvd' ns h)
    exact ordered_square_constraints ye xe cc.symm co.symm nt es eqy eqx
  · exact ordered_square_constraints xe ye cc co ns es eqx eqy

end BealLayers.QuarticCubic

/- Two successive coprime factorizations give an elementary descent
on the quartic x⁴ = z²+3y⁴. -/

namespace BealLayers.QuarticCubic

private theorem split_three_ordered {a b t : ℕ} (co : a.Coprime b) (db : 3∣b)
    (eqn : a*b=3*t^4) : ∃ r s : ℕ, a=r^4 ∧ b=3*s^4 ∧ r.Coprime s ∧ ¬3∣r := by
  obtain ⟨y,hy⟩ := db
  have cp := co.coprime_dvd_right (hy ▸ dvd_mul_left _ _ : y∣b)
  have eq : a*y=t^4 := by rw [hy] at eqn; nlinarith only [eqn]
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.gcd_eq_one) eq
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.symm.gcd_eq_one) ((mul_comm ..).trans eq)
  refine ⟨r,s,hr,hs ▸ hy,?_,?_⟩
  · rw [hr,hs] at cp
    simpa only [Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] using cp
  · intro h
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) (hr ▸ dvd_pow h (by decide)) ⟨y,hy⟩) co

theorem three_times_fourth_split {a b t : ℕ} (co : a.Coprime b) (eq : a*b=3*t^4) :
    ∃ r s : ℕ, r.Coprime s ∧ ¬3∣r ∧ ((a=r^4 ∧ b=3*s^4) ∨ (b=r^4 ∧ a=3*s^4)) := by
  rcases Nat.prime_three.dvd_mul.mp (eq ▸ dvd_mul_right 3 _) with da|db
  · obtain ⟨r,s,br,as,rs,r3⟩ := split_three_ordered co.symm da ((mul_comm ..).trans eq)
    exact ⟨r,s,rs,r3,Or.inr ⟨br,as⟩⟩
  · obtain ⟨r,s,ar,bs,rs,r3⟩ := split_three_ordered co db eq
    exact ⟨r,s,rs,r3,Or.inl ⟨ar,bs⟩⟩

private theorem odd_pair_halves {x y : ℕ} (lt : y<x) (xo : Odd x) (yo : Odd y) (co : x.Coprime y) :
    ∃ l r : ℕ, 0<l ∧ 0<r ∧ l.Coprime r ∧ l+r=x ∧ l+y=r ∧ x^2=y^2+4*(l*r) := by
  let l := (x-y)/2
  let r := l+y
  have ox := Nat.odd_iff.mp xo
  have oy := Nat.odd_iff.mp yo
  have lp : 0<l := by dsimp [l]; omega
  have sum : l+r=x := by dsimp [l,r]; omega
  refine ⟨l,r,lp,by dsimp [r]; omega,?_,sum,rfl,?_⟩
  · by_contra h
    obtain ⟨p,pp,p1,p2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,sum ▸ dvd_add p1 p2,
      (Nat.dvd_add_iff_right p1).mpr p2⟩) co
  · rw [←sum]; dsimp [r]; ring

private theorem initial_data {x y z : ℕ} (cop : x.Coprime y) (eq : x^4=z^2+3*y^4) :
    Odd x ∧ 2∣y ∧ Odd z ∧ x.Coprime z := by
  have yd : 2∣y := by
    by_contra hn
    obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp (fun he => hn (even_iff_two_dvd.mp he))
    have h := congrArg (fun n : ℕ => (n:ZMod 16)) eq
    rw [hj] at h; push_cast at h
    exact (by decide : ∀ a b c : ZMod 16, a^4≠b^2+3*(2*c+1)^4) _ _ _ h
  have xo : Odd x := Nat.not_even_iff_odd.mp (fun he =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (even_iff_two_dvd.mp he) yd) cop)
  have zo : Odd z := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact (xo.pow (n:=4)).not_two_dvd_nat (eq ▸ dvd_add (dvd_pow (even_iff_two_dvd.mp he) (by decide))
      (dvd_mul_of_dvd_right (dvd_pow yd (by decide)) 3))
  refine ⟨xo,yd,zo,?_⟩
  by_contra nc
  obtain ⟨p,pp,px,pz⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have ds : p∣3*y^4 := (Nat.dvd_add_iff_right (dvd_pow pz (by decide : (2:ℕ)≠0))).mpr
    (eq ▸ dvd_pow px (by decide))
  rcases pp.dvd_mul.mp ds with p3|py
  · have pe := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp p3
    subst p
    obtain ⟨k,hk⟩ := px
    obtain ⟨w,hw⟩ := pz
    have eq3 : 3*w^2+y^4=27*k^4 := by rw [hk,hw] at eq; nlinarith only [eq]
    have y3 : 3∣y^4 := (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr
      (eq3 ▸ show 3∣27*k^4 from ⟨9*k^4,by ring⟩)
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) ⟨k,hk⟩ (Nat.prime_three.dvd_of_dvd_pow y3)) cop
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,px,pp.dvd_of_dvd_pow py⟩) cop

set_option maxHeartbeats 1500000 in
private theorem first_quartic_split {x y z : ℕ} (yp : 0<y) (co : x.Coprime y)
    (eq : x^4=z^2+3*y^4) : ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n.Coprime m ∧
      Odd n ∧ ¬3∣n ∧ x^2=n^4+12*m^4 := by
  obtain ⟨xo,yd,zo,xz⟩ := initial_data co eq
  have lt : z<x^2 := by
    by_contra! hh
    have e := Nat.pow_le_pow_left hh 2
    nlinarith only [e,eq,Nat.pow_pos yp (n:=4)]
  obtain ⟨l,r,lp,rp,lr,sum,_,mul⟩ := odd_pair_halves lt (xo.pow (n:=2)) zo (xz.pow_left 2)
  obtain ⟨t,ht⟩ := yd
  have lm : l*r=12*t^4 := by rw [ht] at eq; nlinarith only [mul,eq]
  obtain ⟨E,O,ep,op,oc,oo,os,om⟩ : ∃ E O : ℕ, 0<E ∧ 0<O ∧ E.Coprime O ∧ Odd O ∧ E+O=x^2 ∧ E*O=12*t^4 := by
    have oddsum := Nat.odd_iff.mp (xo.pow (n:=2))
    by_cases h : Odd r
    · exact ⟨l,r,lp,rp,lr,h,sum,lm⟩
    · have er := mt Nat.odd_iff.mpr h
      exact ⟨r,l,rp,lp,lr.symm,Nat.odd_iff.mpr (by omega),(add_comm ..).trans sum,(mul_comm ..).trans lm⟩
  have cop4 : (4:ℕ).Coprime O := (Nat.prime_two.coprime_iff_not_dvd.mpr oo.not_two_dvd_nat).pow_left 2
  obtain ⟨W,hW⟩ := cop4.dvd_of_dvd_mul_right (om ▸ show 4∣12*t^4 from ⟨3*t^4,by ring⟩)
  have co' := oc.coprime_dvd_left (hW ▸ dvd_mul_left _ _ : W∣E)
  have fac : W*O=3*t^4 := by rw [hW] at om; nlinarith only [om]
  obtain ⟨n,m,nm,n3,⟨wn,om'⟩|⟨on,wm⟩⟩ := three_times_fourth_split co' fac
  · obtain ⟨j,hj⟩ := xo
    have mo : Odd m := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact oo.not_two_dvd_nat (om' ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp he) (by decide)) 3)
    obtain ⟨i,hi⟩ := mo
    rw [hW,wn,om',hi,hj] at os
    have h := congrArg (fun l : ℕ => (l:ZMod 16)) os
    push_cast at h
    exact False.elim ((by decide : ∀ n i j : ZMod 16, 4*n^4+3*(2*i+1)^4≠(2*j+1)^2) _ _ _ h)
  · have no : Odd n := by
      apply Nat.not_even_iff_odd.mp; intro he
      exact oo.not_two_dvd_nat (on ▸ dvd_pow (even_iff_two_dvd.mp he) (by decide))
    have np : 0 < n := by by_contra! le; simp_all [Nat.eq_zero_of_le_zero le]
    have mp : 0 < m := by by_contra! le; simp_all [Nat.eq_zero_of_le_zero le]
    exact ⟨n,m,np,mp,nm,no,n3,by rw [hW,wm,on] at os; nlinarith only [os]⟩

set_option maxHeartbeats 1500000 in
private theorem descend {x y z : ℕ} (yp : 0<y) (co : x.Coprime y) (eq : x^4=z^2+3*y^4) :
    ∃ r s n : ℕ, 0<s ∧ r<x ∧ r.Coprime s ∧ r^4=n^2+3*s^4 := by
  obtain ⟨n,m,np,mp,nm,no,n3,firstEq⟩ := first_quartic_split yp co eq
  have xo := (initial_data co eq).1
  have cp : x.Coprime n := by
    by_contra hh
    obtain ⟨p,pp,px,pn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have d : p∣12*m^4 := (Nat.dvd_add_iff_right (dvd_pow pn (by decide : (4:ℕ)≠0))).mpr
      (firstEq ▸ dvd_pow px (by decide))
    rcases pp.dvd_mul.mp d with p12|pm
    · have cc : p=2 ∨ p=3 := by
        rcases pp.dvd_mul.mp (show p∣(2^2)*3 from p12) with p4|p3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow p4))
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp p3)
      rcases cc with rfl|rfl
      · exact no.not_two_dvd_nat pn
      · exact n3 pn
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pn,pp.dvd_of_dvd_pow pm⟩) nm
  have lt : n^2<x := by
    by_contra! hh
    have e := Nat.pow_le_pow_left hh 2
    nlinarith only [e,firstEq,Nat.pow_pos mp (n:=4)]
  obtain ⟨l,v,lp,vp,lv,sum,diff,e⟩ := odd_pair_halves lt xo (no.pow (n:=2)) (cp.pow_right 2)
  have fac : l*v=3*m^4 := by nlinarith only [e,firstEq]
  obtain ⟨r,s,rs,_,⟨lr,vs⟩|⟨vr,ls⟩⟩ := three_times_fourth_split lv fac
  · obtain ⟨k,hk⟩ := no
    rw [lr,vs,hk] at diff
    have h := congrArg (fun l : ℕ => (l:ZMod 16)) diff
    push_cast at h
    exact False.elim ((by decide : ∀ a b c : ZMod 16, a^4+(2*b+1)^2≠3*c^4) _ _ _ h)
  · have sp : 0<s := by by_contra! le; simp_all [Nat.eq_zero_of_le_zero le]
    have rp : 0<r := by by_contra! le; simp_all [Nat.eq_zero_of_le_zero le]
    refine ⟨r,s,n,sp,?_,rs,by rw [←vr,←diff,ls]; ring⟩
    have small : r^4<x := by omega
    exact lt_of_le_of_lt (Nat.le_self_pow (by decide) r) small

/-- There are no positive primitive points on x⁴−3y⁴=z². The descent
strictly decreases x after two successive factorizations into halves. -/
theorem no_minus_three_quartic_square (x : ℕ) {y z : ℕ} (yp : 0<y) (co : x.Coprime y) :
    x^4≠z^2+3*y^4 := by
  induction x using Nat.strong_induction_on generalizing y z with
  | h x ih =>
    intro eq
    obtain ⟨r,s,n,sp,rx,rs,eq'⟩ := descend yp co eq
    exact ih r rx sp rs eq'

end BealLayers.QuarticCubic

namespace BealLayers.QuarticCubic

private theorem double_fourth_split {L R a:ℕ} (hc:L.Coprime R) (ro:Odd R) (he:L*R=2*a^4) :
    ∃ r s:ℕ, r.Coprime s ∧ L=2*r^4 ∧ R=s^4 ∧ a=r*s := by
  have h2 : 2∣L := (Nat.prime_two.coprime_iff_not_dvd.mpr ro.not_two_dvd_nat).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right 2 _)
  obtain ⟨l,hl⟩ := h2
  have cp := hc.coprime_dvd_left (hl ▸ dvd_mul_left l 2)
  have eq : l*R=a^4 := by rw [hl] at he; nlinarith only [he]
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.gcd_eq_one) eq
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.symm.gcd_eq_one)
    ((mul_comm ..).trans eq)
  refine ⟨r,s,?_,by rw [hl,hr],hs,?_⟩
  · rwa [hr,hs,Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] at cp
  · exact (Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp (by rw [mul_pow,←hr,←hs,eq])

private theorem first_plus_split {a g d b:ℕ} (ha:0<a) (aco:a.Coprime g) (a3:¬3∣a)
    (ao:Odd a) (ge:2∣g) (ed:d^2=a^4+3*g^4) (eb:b^2=a^4+27*g^4) :
    ∃ r s:ℕ, r.Coprime s ∧ a=r*s ∧ 3*d=2*r^4+s^4 := by
  have bo : Odd b := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have h := dvd_pow (even_iff_two_dvd.mp e) (by decide : (2:ℕ)≠0)
    rw [eb] at h
    exact (ao.pow (n:=4)).not_two_dvd_nat ((Nat.dvd_add_left (dvd_mul_of_dvd_right
      (dvd_pow ge (by decide : (4:ℕ)≠0)) 27)).mp h)
  have do' : Odd d := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have h := dvd_pow (even_iff_two_dvd.mp e) (by decide : (2:ℕ)≠0)
    rw [ed] at h
    exact (ao.pow (n:=4)).not_two_dvd_nat ((Nat.dvd_add_left (dvd_mul_of_dvd_right
      (dvd_pow ge (by decide : (4:ℕ)≠0)) 3)).mp h)
  have b3 : ¬3∣b := by
    intro h
    have hh := dvd_pow h (by decide : (2:ℕ)≠0)
    rw [eb] at hh
    exact a3 (Nat.prime_three.dvd_of_dvd_pow ((Nat.dvd_add_left
      (show 3∣27*g^4 from ⟨9*g^4,by ring⟩)).mp hh))
  have cop : d.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp pd pb
    have q2 : ¬p∣2 := fun h => bo.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h ▸ pb)
    have q3 : ¬p∣3 := fun h => b3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h ▸ pb)
    have q24 : ¬p∣24 := by
      intro h
      rcases hp.dvd_mul.mp (show p∣2^3*3 from h) with h|h
      · exact q2 (hp.dvd_of_dvd_pow h)
      · exact q3 h
    have diff := Nat.dvd_sub (dvd_pow pb (by decide : (2:ℕ)≠0)) (dvd_pow pd (by decide : (2:ℕ)≠0))
    have sub : b^2-d^2=24*g^4 := by omega
    rw [sub] at diff
    have qg := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp diff).resolve_left q24)
    have dd := dvd_pow pd (by decide : (2:ℕ)≠0)
    rw [ed] at dd
    have qa := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow qg (by decide : (4:ℕ)≠0)) 3)).mp dd)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt qa qg) aco
  have lt : b<3*d := by
    by_contra! h
    have ht := Nat.pow_le_pow_left h 2
    nlinarith only [eb,ed,ht,Nat.pow_pos (n:=4) ha]
  have bp := Nat.odd_iff.mp bo
  have dp := Nat.odd_iff.mp do'
  obtain ⟨L,hL⟩ := (show 2∣3*d-b by omega)
  let R := L+b
  have hsum : L+R=3*d := by dsimp [R]; omega
  have prod : L*R=2*a^4 := by
    dsimp [R] at hsum ⊢
    nlinarith only [ed,eb,congrArg (fun n:ℕ => n^2) hsum]
  have lr : L.Coprime R := by
    apply Nat.coprime_of_dvd
    intro p hp pl pr
    have cpp := (Nat.dvd_add_iff_right pl).mpr pr
    have ps := hsum ▸ dvd_add pl pr
    have q3 : ¬p∣3 := fun h => b3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h ▸ cpp)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((hp.dvd_mul.mp ps).resolve_left q3) cpp) cop
  by_cases ro : Odd R
  · obtain ⟨r,s,rs,hl,hr,aa⟩ := double_fourth_split lr ro prod
    exact ⟨r,s,rs,aa,by omega⟩
  · have lo : Odd L := Nat.odd_iff.mpr (by have h := mt Nat.odd_iff.mpr ro; omega)
    obtain ⟨r,s,rs,hr,hl,aa⟩ := double_fourth_split lr.symm lo ((mul_comm ..).trans prod)
    exact ⟨r,s,rs,aa,by omega⟩

private theorem two_quartic_gap_forbidden {x y w:ℕ} (hx:0<x) (hy:0<y) (hw:0<w) :
    x^4≠y^4+w^2 ∧ x^4≠y^4+3*w^2 := by
  refine ⟨?_,BealLayers.no_three_square_between_quartics hx hy hw⟩
  intro e
  have hxy : y<x := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 4
    have wp := Nat.pow_pos (n:=2) hw
    omega
  apply FermatTriangle.not_isSquare_mul_mul_sq_sub_sq (Nat.pow_pos hy)
    (Nat.pow_lt_pow_left hxy (by decide : (2:ℕ)≠0))
  refine ⟨x*y*w,?_⟩
  have dh : (x^2)^2-(y^2)^2=w^2 := by rw [←pow_mul,←pow_mul]; change x^4-y^4=w^2; omega
  rw [dh]; ring

private theorem factor_quartic_gap {r s g:ℕ} (rg:r.Coprime s)
    (r3:¬3∣r) (s3:¬3∣s) (hr:0<r) (hs:0<s) (hg:0<g)
    (he : ((r:ℤ)^4-s^4)*(4*(r:ℤ)^4-s^4)=27*(g:ℤ)^4) : False := by
  have r0 : (r:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp r3
  have s0 : (s:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp s3
  have h3 : (3:ℤ)∣(r:ℤ)^4-s^4 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact (by decide : ∀ a b:ZMod 3, a≠0 → b≠0 → a^4-b^4=0) _ _ r0 s0
  obtain ⟨G,hG⟩ := h3
  let H := G+(r:ℤ)^4
  have hH : 4*(r:ℤ)^4-s^4=3*H := by dsimp [H]; linarith only [hG]
  rw [hG,hH] at he
  have prod : G*H=3*(g:ℤ)^4 := by linarith only [he]
  have abprod : G.natAbs*H.natAbs=3*g^4 := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,show (3:ℤ).natAbs=3 by decide]
      using congrArg Int.natAbs prod
  have cop : G.natAbs.Coprime H.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp pg ph
    have hgz : (p:ℤ)∣G := Int.natAbs_dvd_natAbs.mp (by simpa using pg)
    have hhz : (p:ℤ)∣H := Int.natAbs_dvd_natAbs.mp (by simpa using ph)
    have hrz : (p:ℤ)∣(r:ℤ)^4 := (dvd_add_right hgz).mp hhz
    have hsz : (p:ℤ)∣(s:ℤ)^4 := by
      have eq : (s:ℤ)^4=(r:ℤ)^4-3*G := by linarith only [hG]
      rw [eq]; exact dvd_sub hrz (dvd_mul_of_dvd_right hgz 3)
    have pr : p∣r^4 := by exact_mod_cast hrz
    have ps : p∣s^4 := by exact_mod_cast hsz
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow pr) (hp.dvd_of_dvd_pow ps)) rg
  obtain ⟨u,v,_,_,dir⟩ := three_times_fourth_split cop abprod
  have nonzero : 0<G.natAbs := by
    by_contra! h
    have h0 : G.natAbs=0 := by omega
    rw [h0,zero_mul] at abprod
    have hp := Nat.pow_pos (n:=4) hg
    omega
  have gap : ((r:ℤ)^4-s^4).natAbs=3*G.natAbs := by rw [hG,Int.natAbs_mul]; rfl
  have classify : ∃ w:ℕ, 0<w ∧ (3*G.natAbs=w^2 ∨ 3*G.natAbs=3*w^2) := by
    rcases dir with ⟨gu,_⟩|⟨_,gv⟩
    · have up : 0<u := by
        by_contra! o
        have hu : u=0 := by omega
        simp [gu,hu] at nonzero
      exact ⟨u^2,by positivity,Or.inr (by rw [gu]; ring)⟩
    · have vp : 0<v := by
        by_contra! o
        have hv : v=0 := by omega
        simp [gv,hv] at nonzero
      exact ⟨3*v^2,by positivity,Or.inl (by rw [gv]; ring)⟩
  obtain ⟨w,wp,hclass⟩ := classify
  rcases le_total ((s:ℤ)^4) ((r:ℤ)^4) with hle|hle
  · have e := congrArg (fun n:ℕ => (n:ℤ)) gap
    rw [Int.natCast_natAbs,abs_of_nonneg (by linarith only [hle])] at e
    rcases hclass with h|h
    · rw [h] at e
      apply (two_quartic_gap_forbidden hr hs wp).1
      exact_mod_cast (show (r:ℤ)^4=(s:ℤ)^4+(w:ℤ)^2 by push_cast at e; linarith only [e])
    · rw [h] at e
      apply (two_quartic_gap_forbidden hr hs wp).2
      exact_mod_cast (show (r:ℤ)^4=(s:ℤ)^4+3*(w:ℤ)^2 by push_cast at e; linarith only [e])
  · have e := congrArg (fun n:ℕ => (n:ℤ)) gap
    rw [Int.natCast_natAbs,abs_of_nonpos (by linarith only [hle])] at e
    rcases hclass with h|h
    · rw [h] at e
      apply (two_quartic_gap_forbidden hs hr wp).1
      exact_mod_cast (show (s:ℤ)^4=(r:ℤ)^4+(w:ℤ)^2 by push_cast at e; linarith only [e])
    · rw [h] at e
      apply (two_quartic_gap_forbidden hs hr wp).2
      exact_mod_cast (show (s:ℤ)^4=(r:ℤ)^4+3*(w:ℤ)^2 by push_cast at e; linarith only [e])

/-- The two square marks in the odd-cube quartic difference chamber
cannot occur simultaneously. -/
theorem plus_three_twentyseven_quartic_impossible {a g d b:ℕ} (ha:0<a) (hg:0<g)
    (aco:a.Coprime g) (a3:¬3∣a) (ao:Odd a) (ge:2∣g)
    (ed:d^2=a^4+3*g^4) (eb:b^2=a^4+27*g^4) : False := by
  obtain ⟨r,s,rs,ars,sum⟩ := first_plus_split ha aco a3 ao ge ed eb
  have r3 : ¬3∣r := fun h => a3 (ars ▸ dvd_mul_of_dvd_left h s)
  have s3 : ¬3∣s := fun h => a3 (ars ▸ dvd_mul_of_dvd_right h r)
  have pos : 0<r ∧ 0<s := by
    rw [ars] at ha
    exact ⟨Nat.pos_of_mul_pos_right ha,Nat.pos_of_mul_pos_left ha⟩
  apply factor_quartic_gap rs r3 s3 pos.1 pos.2 hg
  rw [ars] at ed
  have h1 : (d:ℤ)^2=((r:ℤ)*s)^4+3*(g:ℤ)^4 := by exact_mod_cast ed
  have h2 : 3*(d:ℤ)=2*(r:ℤ)^4+(s:ℤ)^4 := by exact_mod_cast sum
  have hs' := congrArg (fun n:ℤ => n^2) h2
  linarith only [h1,hs']

end BealLayers.QuarticCubic

/- All placements and signs of the primitive Fermat signature (4,4,3).
The cubic parametrizations agree with Cohen, Number Theory II,
Proposition 14.6.6, and Bennett–Chen–Dahmen–Yazdani, section 5.
The two terminal square tests here use integer descents. -/

namespace BealLayers.QuarticCubic

private theorem abs_sq_int (q : ℤ) : (q.natAbs:ℤ)^2=q^2 := by rw [Int.natCast_natAbs,sq_abs]
private theorem abs_fourth_int (q : ℤ) : (q.natAbs:ℤ)^4=q^4 := by
  calc
    (q.natAbs:ℤ)^4 = ((q.natAbs:ℤ)^2)^2 := by ring
    _ = q^4 := by rw [abs_sq_int]; ring

private theorem no_odd_addend_even_cube {a b c : ℕ} (ao : Odd a) (ce : Even c) :
    a^4+b^4≠c^3 := by
  intro eq
  obtain ⟨u,hu⟩ := ao
  obtain ⟨v,hv⟩ := even_iff_two_dvd.mp ce
  have h := congrArg (fun n:ℕ => (n:ZMod 4)) eq
  rw [hu,hv] at h
  push_cast at h
  exact (by decide : ∀ u b v : ZMod 4, (2*u+1)^4+b^4≠(2*v)^3) _ _ _ h

/-- Two fourth powers of positive coprime bases cannot sum to a cube. -/
theorem primitive_fourth_sum_no_cube {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b) :
    a^4+b^4≠c^3 := by
  intro eq
  have oc : Odd c := by
    apply Nat.not_even_iff_odd.mp; intro ce
    have ae := (Nat.even_or_odd a).resolve_right (fun ao => no_odd_addend_even_cube ao ce eq)
    have be := (Nat.even_or_odd b).resolve_right (fun bo => no_odd_addend_even_cube bo ce ((add_comm ..).trans eq))
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (even_iff_two_dvd.mp ae) (even_iff_two_dvd.mp be)) co
  obtain ⟨s,t,st,ea,eb⟩ := quartic_sum_gaussian_parameters co oc eq
  obtain ⟨α,γ,_,δ,_,g0,cg,_,_,_,_,ed⟩ := square_constraints
    (by exact_mod_cast ap.ne' : (a:ℤ)≠0) (by exact_mod_cast bp.ne' : (b:ℤ)≠0) co.isCoprime st
    (e:= -1) (by simp) (by linear_combination ea) (by linear_combination eb)
  apply no_minus_three_quartic_square α.natAbs (y:=γ.natAbs) (z:=δ.natAbs)
    (Int.natAbs_pos.mpr g0) (Int.isCoprime_iff_nat_coprime.mp cg)
  exact_mod_cast (show (α.natAbs:ℤ)^4=(δ.natAbs:ℤ)^2+3*(γ.natAbs:ℤ)^4 by
    rw [abs_fourth_int,abs_fourth_int,abs_sq_int]; linear_combination -ed)

/-- The positive difference of fourth powers of coprime bases cannot
be the cube of a nonzero integer. -/
theorem primitive_fourth_difference_no_cube {a b c : ℕ} (bp : 0<b) (cp : 0<c)
    (co : a.Coprime b) : b^4+c^3≠a^4 := by
  intro eq
  have ba : b<a := by
    by_contra! le; have h := Nat.pow_le_pow_left le 4
    have hh := Nat.pow_pos cp (n:=3); omega
  rcases Nat.even_or_odd c with ce|oc
  · have dc := dvd_pow (even_iff_two_dvd.mp ce) (by decide : (3:ℕ)≠0)
    have iff : 2∣a ↔ 2∣b := by
      constructor
      · intro ha
        exact Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_left dc).mp (eq ▸ dvd_pow ha (by decide)))
      · intro hb
        exact Nat.prime_two.dvd_of_dvd_pow (eq ▸ dvd_add (dvd_pow hb (by decide)) dc)
    have ao : Odd a := Nat.not_even_iff_odd.mp (fun e =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (even_iff_two_dvd.mp e) (iff.mp (even_iff_two_dvd.mp e))) co)
    have bo : Odd b := Nat.not_even_iff_odd.mp (fun e => ao.not_two_dvd_nat (iff.mpr (even_iff_two_dvd.mp e)))
    exact BealLayers.odd_quartics_no_cubic_difference bp ba ao bo co eq
  · obtain ⟨s,t,st,ea,eb⟩ := quartic_difference_parameters ba co oc eq
    obtain ⟨α,γ,β,δ,a0,g0,cg,a3,ao,ge,eb',ed⟩ := square_constraints
      (by exact_mod_cast (lt_trans bp ba).ne' : (a:ℤ)≠0) (by exact_mod_cast bp.ne' : (b:ℤ)≠0)
      co.isCoprime st (e:=1) (by simp) (by linear_combination ea) (by linear_combination eb)
    apply plus_three_twentyseven_quartic_impossible (a:=α.natAbs) (g:=γ.natAbs) (b:=β.natAbs) (d:=δ.natAbs)
      (Int.natAbs_pos.mpr a0) (Int.natAbs_pos.mpr g0) (Int.isCoprime_iff_nat_coprime.mp cg)
      (fun h => a3 (Int.natAbs_dvd_natAbs.mp h)) ao.natAbs (even_iff_two_dvd.mp ge.natAbs)
    · exact_mod_cast (show (δ.natAbs:ℤ)^2=(α.natAbs:ℤ)^4+3*(γ.natAbs:ℤ)^4 by
        rw [abs_sq_int,abs_fourth_int,abs_fourth_int]; linear_combination ed)
    · exact_mod_cast (show (β.natAbs:ℤ)^2=(α.natAbs:ℤ)^4+27*(γ.natAbs:ℤ)^4 by
        rw [abs_sq_int,abs_fourth_int,abs_fourth_int]; linear_combination eb')

/-- All signed primitive placements of (4,4,3), including negative
cubes. The individual terms have arbitrary nonzero integer bases. -/
theorem signed_primitive_fourth_pair {x y z : ℤ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (co : x.natAbs.Coprime y.natAbs) : x^4+y^4≠z^3 ∧ x^4-y^4≠z^3 := by
  have px := Int.natAbs_pos.mpr hx
  have py := Int.natAbs_pos.mpr hy
  have pz := Int.natAbs_pos.mpr hz
  have sign : z=(z.natAbs:ℤ) ∨ z= -(z.natAbs:ℤ) := by omega
  have plus := primitive_fourth_sum_no_cube (c:=z.natAbs) px py co
  have diff := primitive_fourth_difference_no_cube py pz co
  have revv := primitive_fourth_difference_no_cube px pz co.symm
  rw [←abs_fourth_int x,←abs_fourth_int y]
  constructor <;> intro eq
  · rcases sign with h|h <;> rw [h] at eq
    · exact plus (by exact_mod_cast eq)
    · have zp : (0:ℤ)<(z.natAbs:ℤ)^3 := by positivity
      nlinarith only [eq,zp,show (0:ℤ)≤(x.natAbs:ℤ)^4 by positivity,show (0:ℤ)≤(y.natAbs:ℤ)^4 by positivity]
  · rcases sign with h|h <;> rw [h] at eq
    · exact diff (by exact_mod_cast (show (y.natAbs:ℤ)^4+(z.natAbs:ℤ)^3=(x.natAbs:ℤ)^4 by linarith only [eq]))
    · exact revv (by exact_mod_cast (show (x.natAbs:ℤ)^4+(z.natAbs:ℤ)^3=(y.natAbs:ℤ)^4 by nlinarith only [eq]))

end BealLayers.QuarticCubic

namespace BealLayers

/-- The same powered integer can carry either mark independently of
the displayed exponent in its original representation. -/
def cubeOrFourth (n : ℕ) : Prop := (∃ x : ℕ, n=x^3) ∨ (∃ x : ℕ, n=x^4)

private theorem roots_coprime {a b i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (co : (a^i).Coprime (b^j)) : a.Coprime b := by
  rwa [Nat.coprime_pow_left_iff hi,Nat.coprime_pow_right_iff hj] at co

/-- Every placement of cubic or quartic marks on a primitive positive
sum is impossible. The original exponents can be arbitrary. -/
theorem no_primitive_cube_fourth_marks {X Y Z : ℕ} (hx : 0<X) (hy : 0<Y)
    (co : X.Coprime Y) (sum : X+Y=Z)
    (mx : cubeOrFourth X) (my : cubeOrFourth Y) (mz : cubeOrFourth Z) : False := by
  have cx : X.Coprime Z := by simpa [←sum] using co
  have cy : Y.Coprime Z := by simpa [←sum,add_comm X Y] using co.symm
  have hz : 0<Z := sum ▸ add_pos hx hy
  rcases mx with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases my with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    rcases mz with ⟨c,rfl⟩ | ⟨c,rfl⟩
  all_goals have ap : 0<a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
  all_goals have bp : 0<b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hy
  all_goals have cp : 0<c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hz
  · exact fermatLastTheoremThree a b c ap.ne' bp.ne' cp.ne' sum
  · exact primitive_cubic_quartic_sum ap bp (roots_coprime (by decide) (by decide) co) sum
  · exact primitive_cubic_quartic_difference ap bp (roots_coprime (by decide) (by decide) cx) sum
  · exact QuarticCubic.primitive_fourth_difference_no_cube bp ap (roots_coprime (by decide) (by decide) cy).symm ((add_comm ..).trans sum)
  · exact primitive_cubic_quartic_difference bp ap (roots_coprime (by decide) (by decide) cy) ((add_comm ..).trans sum)
  · exact QuarticCubic.primitive_fourth_difference_no_cube ap bp (roots_coprime (by decide) (by decide) cx).symm sum
  · exact QuarticCubic.primitive_fourth_sum_no_cube ap bp (roots_coprime (by decide) (by decide) co) sum
  · exact fermatLastTheoremFour a b c ap.ne' bp.ne' cp.ne' sum

theorem no_primitive_multiples_of_three_or_four {a b c i j r : ℕ}
    (ha : 0<a) (hb : 0<b) (co : a.Coprime b)
    (hi : 3∣i ∨ 4∣i) (hj : 3∣j ∨ 4∣j) (hr : 3∣r ∨ 4∣r) : a^i+b^j≠c^r := by
  have mark {x n : ℕ} (h : 3∣n ∨ 4∣n) : cubeOrFourth (x^n) := by
    rcases h with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact Or.inl ⟨x^k,by rw [←pow_mul,Nat.mul_comm]⟩
    · exact Or.inr ⟨x^k,by rw [←pow_mul,Nat.mul_comm]⟩
  exact fun e => no_primitive_cube_fourth_marks (Nat.pow_pos ha) (Nat.pow_pos hb)
    ((co.pow_left i).pow_right j) e (mark hi) (mark hj) (mark hr)

end BealLayers
