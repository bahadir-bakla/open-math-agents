import Mathlib

namespace BealLayers.Golden

/-- Integers of the real quadratic field of discriminant five. -/
abbrev G := QuadraticAlgebra ℤ 1 1

theorem golden_norm (z:G) : z.norm=z.re^2+z.re*z.im-z.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

private theorem golden_norm_ne {z:G} (hz:z≠0) : z.norm≠0 := by
  intro eq
  rw [golden_norm] at eq
  by_cases zi : z.im=0
  · rw [zi] at eq
    apply hz
    ext <;> simp <;> nlinarith
  · have ziQ : (z.im:ℚ)≠0 := by exact_mod_cast zi
    have eqQ : (z.re:ℚ)^2+z.re*z.im-(z.im:ℚ)^2=0 := by exact_mod_cast eq
    apply (by norm_num : ¬IsSquare (5:ℚ))
    refine ⟨(2*z.re+z.im)/z.im,?_⟩
    field_simp
    linarith only [eqQ]

private def gsize (z:G) := z.norm.natAbs

private def rounded (a b:ℤ) := if 0<b then round ((a:ℚ)/b) else -round ((a:ℚ)/(-b))

private theorem round_pos_bound {a b:ℤ} (hb:0<b) :
    4*(a-b*round ((a:ℚ)/b))^2≤b^2 := by
  let q := round ((a:ℚ)/b)
  have pos : (0:ℚ)<b := by exact_mod_cast hb
  obtain ⟨lo,hi⟩ := abs_le.mp (abs_sub_round ((a:ℚ)/b))
  have hh := (div_le_iff₀ pos).mp (show (a:ℚ)/b ≤ q+1/2 by dsimp [q]; linarith)
  have hl := (le_div_iff₀ pos).mp (show (q:ℚ)-1/2 ≤ a/b by dsimp [q]; linarith)
  have sq := mul_nonneg (show (0:ℚ)≤b+2*(a-b*q) by linarith)
    (show (0:ℚ)≤b-2*(a-b*q) by linarith)
  change 4*(a-b*q)^2≤b^2
  exact_mod_cast (show (4:ℚ)*((a:ℚ)-b*q)^2≤b^2 by nlinarith)

private theorem rounded_bound (a b:ℤ) (hb:b≠0) : 4*(a-b*rounded a b)^2≤b^2 := by
  by_cases pos : 0<b
  · simpa [rounded,pos] using round_pos_bound (a:=a) pos
  · have h := round_pos_bound (a:=a) (show 0< -b by omega)
    simpa [rounded,pos] using h

private def gquo (x y:G) : G :=
  ⟨rounded (x*star y).re y.norm,rounded (x*star y).im y.norm⟩
private def grem (x y:G) := x-y*gquo x y

private theorem gsmall (x y:G) (hy:y≠0) : gsize (grem x y)<gsize y := by
  have yn := golden_norm_ne hy
  let z := x*star y
  let r := z.re-y.norm*(gquo x y).re
  let s := z.im-y.norm*(gquo x y).im
  have rr : 4*r^2≤y.norm^2 := rounded_bound _ _ yn
  have ss : 4*s^2≤y.norm^2 := rounded_bound _ _ yn
  have rp : grem x y*star y=z-algebraMap ℤ G y.norm*gquo x y := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]; dsimp only [grem,z]; ring
  have np : (grem x y).norm*y.norm=r^2+r*s-s^2 := by
    rw [←QuadraticAlgebra.norm_star y,←map_mul,rp,golden_norm]
    dsimp only [r,s]
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  have h0 : 0<y.norm^2 := sq_pos_of_ne_zero yn
  have bound : |r^2+r*s-s^2|<y.norm^2 := abs_lt.mpr
    ⟨by nlinarith [sq_nonneg (r+s),sq_nonneg r],
     by nlinarith [sq_nonneg (r-s),sq_nonneg s]⟩
  rw [←np,abs_mul,←sq_abs y.norm,sq] at bound
  have lt : |(grem x y).norm| < |y.norm| := lt_of_mul_lt_mul_right bound (abs_nonneg _)
  exact_mod_cast (show ((gsize (grem x y):ℕ):ℤ)<((gsize y:ℕ):ℤ) by
    simpa only [gsize,Int.natCast_natAbs] using lt)

instance goldenEuclideanDomain : EuclideanDomain G :=
  { (inferInstance : CommRing G), (inferInstance : Nontrivial G) with
    quotient := gquo
    remainder := grem
    quotient_zero := by intro a; ext <;> simp [gquo,rounded]
    quotient_mul_add_remainder_eq := by intro a b; dsimp [grem]; ring
    r := fun x y => gsize x<gsize y
    r_wellFounded := (measure gsize).wf
    remainder_lt := gsmall
    mul_left_not_lt := by
      intro x y hy
      change ¬gsize (x*y)<gsize x
      simp only [gsize,map_mul,Int.natAbs_mul]
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (golden_norm_ne hy))) }

/-- Multiplying a scalar-mod-five unit by one of the adjacent fifth powers
of the fundamental unit shrinks its second coordinate. -/
private theorem golden_unit_shrink {a b:ℤ} (hb:b≠0) (hN:|a^2+5*a*b-25*b^2|=1) :
    |a+8*b| < |b| ∨ |a-3*b| < |b| := by
  by_contra! h
  let L := a+8*b
  let R := a-3*b
  have prod : L*R=b^2+(a^2+5*a*b-25*b^2) := by dsimp [L,R]; ring
  have bd : |L| * |R| ≤ b^2+1 := by
    rw [←abs_mul,prod,←hN]
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg (sq_nonneg b)])
  have dif : 11 * |b| ≤ |L| + |R| := by
    have eq : L-R=11*b := by dsimp [L,R]; ring
    have e := abs_sub L R
    rw [eq,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤11)] at e
    exact e
  have l : |b| ≤ |L| := h.1
  have r : |b| ≤ |R| := h.2
  have m1 := mul_le_mul_of_nonneg_left r (abs_nonneg L)
  have m2 := mul_le_mul_of_nonneg_right l (abs_nonneg R)
  have m3 := mul_le_mul_of_nonneg_right dif (abs_nonneg b)
  nlinarith only [bd,m1,m2,m3,sq_abs b,sq_pos_of_ne_zero hb]

private abbrev phi : G := ⟨0,1⟩
private abbrev iphi : G := ⟨-1,1⟩

/-- The units of the golden integer ring congruent to a scalar modulo
five are exactly fifth powers of units. -/
theorem golden_scalar_unit_fifth (z:G) (hn:|z.norm|=1) (hz:5∣z.im) : ∃w:G,z=w^5 := by
  obtain ⟨b,hb⟩ := hz
  generalize he : b.natAbs=n
  induction n using Nat.strong_induction_on generalizing z b with
  | h n ih =>
    by_cases bn : b=0
    · have zi : z.im=0 := by simp [hb,bn]
      have eq : |z.re^2|=1 := by simpa [golden_norm,zi] using hn
      have zp : z.re=1 ∨ z.re= -1 := by rw [abs_of_nonneg (sq_nonneg _)] at eq; exact sq_eq_one_iff.mp eq
      rcases zp with e|e
      · exact ⟨1,by ext <;> simp [zi,e] <;> decide⟩
      · exact ⟨-1,by ext <;> simp [zi,e] <;> decide⟩
    · have hN : |z.re^2+5*z.re*b-25*b^2|=1 := by
        rw [golden_norm,hb] at hn
        convert hn using 2 <;> ring
      rcases golden_unit_shrink bn hN with l|r
      · let v := z*phi^5
        have hv : v.im=5*(z.re+8*b) := by
          dsimp only [v]; rw [show phi^5=(⟨3,5⟩:G) by decide,QuadraticAlgebra.im_mul,hb]; dsimp; ring
        have vn : |v.norm|=1 := by simp [v,map_mul,map_pow,show phi.norm= -1 by decide,hn]
        have lt : (z.re+8*b).natAbs<n := by rw [←he]; exact_mod_cast (show ((z.re+8*b).natAbs:ℤ)<(b.natAbs:ℤ) by simpa only [Int.natCast_natAbs])
        obtain ⟨w,hw⟩ := ih _ lt v vn _ hv rfl
        refine ⟨w*iphi,?_⟩
        rw [mul_pow,←hw]
        dsimp only [v]
        rw [mul_assoc,←mul_pow,show phi*iphi=1 by decide,one_pow,mul_one]
      · let v := z*iphi^5
        have hv : v.im=5*(z.re-3*b) := by
          dsimp only [v]; rw [show iphi^5=(⟨-8,5⟩:G) by decide,QuadraticAlgebra.im_mul,hb]; dsimp; ring
        have vn : |v.norm|=1 := by simp [v,map_mul,map_pow,show iphi.norm= -1 by decide,hn]
        have lt : (z.re-3*b).natAbs<n := by rw [←he]; exact_mod_cast (show ((z.re-3*b).natAbs:ℤ)<(b.natAbs:ℤ) by simpa only [Int.natCast_natAbs])
        obtain ⟨w,hw⟩ := ih _ lt v vn _ hv rfl
        refine ⟨w*phi,?_⟩
        rw [mul_pow,←hw]
        dsimp only [v]
        rw [mul_assoc,←mul_pow,show iphi*phi=1 by decide,one_pow,mul_one]

end BealLayers.Golden

namespace BealLayers.Golden

abbrev K := QuadraticAlgebra ℚ 1 1

instance goldenIrreducible : Fact (∀r:ℚ, r^2≠1+1*r) := ⟨by
  intro r h
  apply (by norm_num : ¬IsSquare (5:ℚ))
  exact ⟨2*r-1,by linear_combination -4*h⟩⟩

def phiK : K := ⟨0,1⟩
def phiG : G := ⟨0,1⟩

theorem phi_square : phiK^2=phiK+1 := by ext <;> norm_num [phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (1:K).re=1 by rfl,show (1:K).im=0 by rfl]
theorem phiG_square : phiG^2=phiG+1 := by decide

def embed : G →+* K where
  toFun x := ⟨x.re,x.im⟩
  map_one' := by ext <;> rfl
  map_zero' := by ext <;> rfl
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

@[simp] theorem embed_phi : embed phiG=phiK := rfl

theorem embed_injective : Function.Injective embed := by
  intro a b h
  apply QuadraticAlgebra.ext
  · have e := congrArg QuadraticAlgebra.re h
    change (a.re:ℚ)=(b.re:ℚ) at e
    exact_mod_cast e
  · have e := congrArg QuadraticAlgebra.im h
    change (a.im:ℚ)=(b.im:ℚ) at e
    exact_mod_cast e

@[simp] theorem embed_zero_iff {a : G} : embed a=0 ↔ a=0 := by
  exact embed_injective.eq_iff' (map_zero embed)

theorem reduced_rep (x : K) : ∃ a b : G, b ≠ 0 ∧ IsRelPrime a b ∧ x=embed a/embed b := by
  let m := x.re.den
  let n := x.im.den
  let A : G := ⟨x.re.num*n,x.im.num*m⟩
  let B : G := ⟨(m:ℤ)*n,0⟩
  have m0 : m≠0 := x.re.den_ne_zero
  have n0 : n≠0 := x.im.den_ne_zero
  have B0 : B≠0 := by
    intro h
    have hh := congrArg QuadraticAlgebra.re h
    change (m:ℤ)*n=0 at hh
    exact (mul_ne_zero (by exact_mod_cast m0) (by exact_mod_cast n0)) hh
  have den (y : ℚ) : (y.num:ℚ)=y*y.den :=
    (div_eq_iff (by exact_mod_cast y.den_ne_zero)).mp y.num_div_den
  have first : x*embed B=embed A := by
    ext
    · change x.re*((m:ℤ)*n:ℤ)+(1:ℚ)*x.im*0 = ((x.re.num*(n:ℤ):ℤ):ℚ)
      push_cast
      rw [den x.re]
      dsimp [m]; ring
    · change x.re*0+x.im*((m:ℤ)*n:ℤ)+1*x.im*0 = ((x.im.num*(m:ℤ):ℤ):ℚ)
      push_cast
      rw [den x.im]
      dsimp [n]; ring
  obtain ⟨a,b,d,hcop,hA,hB⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B B0
  have d0 : d≠0 := by intro h; exact B0 (by simpa [h] using hB.symm)
  have b0 : b≠0 := by intro h; exact B0 (by simpa [h] using hB.symm)
  refine ⟨a,b,b0,hcop,(eq_div_iff (mt embed_zero_iff.mp b0)).mpr ?_⟩
  rw [← hB,← hA,map_mul,map_mul] at first
  exact mul_left_cancel₀ (mt embed_zero_iff.mp d0) (by linear_combination first)

end BealLayers.Golden

namespace BealLayers.QuinticTransfer
open BealLayers.Golden


abbrev L := QuadraticAlgebra K (-1) (phiK-1)
def zz : L := ⟨0,1⟩
def zbar : L := ⟨phiK-1,-1⟩
def scalar (t:ℚ) : L := ⟨⟨t,0⟩,0⟩
def inc (k:K) : L := ⟨k,0⟩

def num {R:Type*} [CommRing R] (x:R) := -3*x^4+8*x^3-18*x^2+8*x-3
def den {R:Type*} [CommRing R] (x:R) := 4*(x^4-x^3+x^2-x+1)
def biq {R:Type*} [CommRing R] (S P D T:R) :=
  (S^2-4*P*D)*T^2+(-2*P*S-4*P*D+6*S*D+8*D^2)*T+(P^2+6*P*D+8*S*D+17*D^2)

def sumCoord (t:ℚ) : K := ⟨-24*t^8-44*t^7-64*t^6-104*t^5-120*t^4-104*t^3-64*t^2-44*t-24,44*t^7+84*t^6+60*t^5+40*t^4+60*t^3+84*t^2+44*t⟩

def prodCoord (t:ℚ) : K := ⟨9*t^8+24*t^7+64*t^6+144*t^5+315*t^4+144*t^3+64*t^2+24*t+9,-24*t^7-54*t^6-120*t^5-55*t^4-120*t^3-54*t^2-24*t⟩

def denCoord (t:ℚ) : K := ⟨16*t^8+16*t^7+16*t^6+16*t^5+16*t^3+16*t^2+16*t+16,-16*t^7-16*t^6-16*t^2-16*t⟩

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

def beta : K := -(phiK+2)
theorem inc_map (t:K) : inc t=algebraMap K L t := rfl

instance cyclotomic_field : Fact (∀ r:K,r^2≠ -1+(phiK-1)*r) := ⟨by
  intro r hr
  have eq : (2*r-(phiK-1))^2=beta := by
    dsimp [beta]; linear_combination 4*hr+phi_square
  have N:=congrArg QuadraticAlgebra.norm eq
  rw [map_pow] at N
  have b : QuadraticAlgebra.norm beta=5 := by
    norm_num [beta,phiK,QuadraticAlgebra.norm_def,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  rw [b] at N
  exact (by norm_num : ¬IsSquare (5:ℚ)) ⟨_,by simpa [sq] using N.symm⟩⟩

def quart {R:Type*} [CommRing R] (x:R) := x^4-x^3+x^2-x+1
def cubic {R:Type*} [CommRing R] (x:R) := (x+2)*(x^2-x-1)

/-- Covariants of the reciprocal binary quartic give a point on its Jacobian. -/
theorem quartic_hessian {F:Type*} [Field F] [CharZero F] {x v:F}
    (h:v^2=quart x) (nz:quart x≠0) :
    ∃Y:F, Y^2=cubic (num x/den x) := by
  refine ⟨v*(-5*x^6+30*x^5-25*x^4+25*x^2-30*x+5)/(8*(quart x)^2),?_⟩
  change _=cubic (num x/(4*quart x))
  dsimp only [cubic,num]
  rw [div_pow,mul_pow,h]
  field_simp [nz]
  dsimp [quart]; ring

def anti := zz-zbar
theorem anti_sq : anti^2=inc beta := by
  apply QuadraticAlgebra.ext
  · simp [anti,zz,zbar,inc,beta,sq,QuadraticAlgebra.re_mul] <;> linear_combination phi_square
  · simp [anti,zz,zbar,inc,beta,sq,QuadraticAlgebra.im_mul] <;> ring

theorem fixed_inc {t:L} (h:star t=t) : t=inc t.re := by
  have e:=congrArg QuadraticAlgebra.im h
  apply QuadraticAlgebra.ext
  · rfl
  change t.im=0
  change -t.im=t.im at e
  linear_combination -(1/2:K)*e

theorem anti_inc {s:L} (h:star s= -s) : s=anti*inc (s.im/2) := by
  have e:=congrArg QuadraticAlgebra.re h
  change s.re+(phiK-1)*s.im= -s.re at e
  apply QuadraticAlgebra.ext
  · simp [anti,zz,zbar,inc,QuadraticAlgebra.re_mul]; linear_combination (1/2:K)*e
  · simp [anti,zz,zbar,inc,QuadraticAlgebra.im_mul]; ring

private theorem transfer_eq {s t:K} {S T:L} (es:S=anti*inc s) (et:T=inc t)
    (pt:S^2=cubic T) : beta*s^2=cubic t := by
  rw [es,et,mul_pow,anti_sq] at pt
  have e : (algebraMap K L) (beta*s^2)=(algebraMap K L) (cubic t) := by
    simpa only [inc_map,map_mul,map_pow,cubic,map_add,map_sub,map_ofNat,map_one] using pt
  exact (algebraMap K L).injective e

private theorem chord_coordinates {F:Type*} [Field F] {u y v z l T S:F} (un:u-v≠0)
    (pu:y^2=cubic u) (pv:z^2=cubic v) (hl:l*(u-v)=y+z)
    (ht:T=l^2-1-u-v) (hs:S=l*(u-T)-y) :
    S^2=cubic T ∧ biq (u+v) (u*v) 1 T=0 := by
  have line : l^2*(u-v)-2*l*y+(u^2+u*v+v^2+u+v-3)=0 := by
    apply mul_right_cancel₀ un
    dsimp [cubic] at pu pv
    linear_combination (l*(u-v)-y+z)*hl-pu+pv
  constructor
  · rw [hs,ht]
    dsimp only [cubic] at pu ⊢
    linear_combination pu+(u-(l^2-1-u-v))*line
  · apply mul_left_cancel₀ (pow_ne_zero 2 un)
    calc
      (u-v)^2*biq (u+v) (u*v) 1 T =
          ((u-v)^2*(T+1+u+v)-cubic u-cubic v)^2-4*cubic u*cubic v := by dsimp [biq,cubic]; ring
      _ = ((l*(u-v))^2-y^2-z^2)^2-4*y^2*z^2 := by rw [←pu,←pv,ht]; ring
      _ = (u-v)^2*0 := by rw [hl]; ring

set_option maxHeartbeats 1000000 in
/-- Subtract conjugate points in coordinates. The resulting point descends
to the real quadratic twist, while its abscissa obeys the addition equation. -/
theorem conjugate_twist {u y:L} (pt:y^2=cubic u) (ne:u≠star u) :
    ∃ t s:K, beta*s^2=cubic t ∧ biq (u+star u) (u*star u) 1 (inc t)=0 := by
  let v:=star u
  let z:=star y
  have pv:z^2=cubic v := by
    simpa [z,v,cubic,star_sub,star_add,star_mul',star_pow] using congrArg star pt
  have un:u-v≠0 := sub_ne_zero.mpr ne
  let l:=(y+z)/(u-v)
  have hl:l*(u-v)=y+z := div_mul_cancel₀ _ un
  have sl:star l= -l := by
    dsimp only [l,z,v]
    simp only [star_div₀,star_add,star_sub,star_star]
    rw [add_comm (star y) y,←neg_sub u (star u),div_neg]
  let T:=l^2-1-u-v
  have ts:star T=T := by dsimp only [T]; simp [star_sub,star_pow,sl,v]; ring
  let S:=l*(u-T)-y
  have ss:star S= -S := by
    dsimp only [S]
    rw [star_sub,star_mul',star_sub,ts,sl]
    change _-z=_
    linear_combination hl
  obtain ⟨st,bq⟩:=chord_coordinates (T:=T) (S:=S) un pt pv hl rfl rfl
  have tr:=fixed_inc ts
  have sr:=anti_inc ss
  refine ⟨T.re,S.im/2,?_,?_⟩
  · exact transfer_eq sr tr st
  · exact (congrArg (biq (u+v) (u*v) 1) tr).symm.trans bq

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden


def numAt (t:ℚ) : L := ⟨⟨3*t^4+8*t^3+18*t^2-3,-3*t^4-8*t^3⟩,⟨3*t^4+8*t^3+18*t^2+8*t,-8*t^3-18*t^2⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem numAt_eq (t:ℚ) : num (scalar t*zz)=numAt t := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [num,numAt,scalar,zz,phiK,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

def denAt (t:ℚ) : L := ⟨⟨-4*t^4-4*t^3-4*t^2+4,4*t^4+4*t^3⟩,⟨-4*t^4-4*t^3-4*t^2-4*t,4*t^3+4*t^2⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem denAt_eq (t:ℚ) : den (scalar t*zz)=denAt t := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [den,denAt,scalar,zz,phiK,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem sumCoord_eq (t:ℚ) : numAt t*star (denAt t)+star (numAt t)*denAt t=inc (sumCoord t) := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [numAt,denAt,inc,sumCoord,phiK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem prodCoord_eq (t:ℚ) : numAt t*star (numAt t)=inc (prodCoord t) := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [numAt,denAt,inc,prodCoord,phiK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem denCoord_eq (t:ℚ) : denAt t*star (denAt t)=inc (denCoord t) := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [numAt,denAt,inc,denCoord,phiK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem equal_conjugate_roots {t:ℚ} (eq : numAt t*star (denAt t)=star (numAt t)*denAt t) :
    t=0 ∨ t=1 ∨ t= -1 := by
  have e:=congrArg (fun a:L => a.im.re) (sub_eq_zero.mpr eq)
  have h : -40*t*(t-1)*(t+1)^3*(t^2+t+1)=0 := by
    convert e using 1 <;> norm_num [numAt,denAt,phiK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
  have pos : 0<t^2+t+1 := by nlinarith [sq_nonneg (2*t+1)]
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · rcases mul_eq_zero.mp h with h|h
      · left; rcases mul_eq_zero.mp h with h|h
        · norm_num at h
        · exact h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (by have := eq_zero_of_pow_eq_zero h; linarith))
  · linarith


end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate0 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) (-2)=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (3025*t^16+8800*t^15+21600*t^14+42400*t^13+27850*t^12+13600*t^11+22500*t^10+43200*t^9+97300*t^8+43200*t^7+22500*t^6+13600*t^5+27850*t^4+42400*t^3+21600*t^2+8800*t+3025:ℚ)=0 ∧ (-8800*t^15-20700*t^14-12800*t^13-19450*t^12-8800*t^11-5100*t^10-46400*t^9-16225*t^8-46400*t^7-5100*t^6-8800*t^5-19450*t^4-12800*t^3-20700*t^2-8800*t:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (10682666231168486328125:ℚ)*(1)=0 := by
    linear_combination (218163971695050050560*t^14+368404345989990993024*t^13+72307861111403325344*t^12+434311641383703315264*t^11-68396051549382773920*t^10+171585396307698289600*t^9+1039154767036724819128*t^8-287602407257346035712*t^7+1340328905823919804748*t^6-758113599842019521120*t^5+717144097963267238990*t^4+15016874484204907104*t^3+301355484166441620544*t^2+319441828275177469984*t+3531459911130078125)*co.1+(74993865270173454880*t^15+168396941641315077592*t^14+423556039290176654688*t^13+770007570499956357060*t^12+179223241859581555648*t^11+218487683371985063012*t^10+416407188075463727904*t^9+796000563265553654001*t^8+1885198487087534452320*t^7-179630096003327324604*t^6+676957724414300808064*t^5-102955961100128316688*t^4+756761368455819376288*t^3+554410525560350520960*t^2+165095282161875570848*t+113339588380722333432)*co.2

  norm_num at e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate1 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) phiK=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (2225*t^16+6200*t^15+15400*t^14+30600*t^13+46650*t^12+84400*t^11+91500*t^10+105800*t^9+173700*t^8+105800*t^7+91500*t^6+84400*t^5+46650*t^4+30600*t^3+15400*t^2+6200*t+2225:ℚ)=0 ∧ (-400*t^16-3600*t^15-5300*t^14-12200*t^13-39050*t^12-34400*t^11-75100*t^10-100600*t^9-15025*t^8-100600*t^7-75100*t^6-34400*t^5-39050*t^4-12200*t^3-5300*t^2-3600*t-400:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (3434407701171875:ℚ)*(1)=0 := by
    linear_combination (-47827477120*t^15-327064181504*t^14+281289835232*t^13-242964716448*t^12-1855886495088*t^11+5296868769376*t^10-2160900251728*t^9+4570544007224*t^8+19782670817304*t^7-15705964776836*t^6+13145817023232*t^5+9156707385026*t^4-2762476382008*t^3+7282705603752*t^2-4575020398248*t+1386361422611)*co.1+(-266040341480*t^15-166257331656*t^14-324827464440*t^13-1684537188*t^12+1504209209400*t^11+128681096324*t^10+7818339095328*t^9+5709041360575*t^8-549962977776*t^7+24309915792020*t^6+4500395008648*t^5+3066501783984*t^4+7952130297640*t^3-627816385088*t^2+3909505642120*t-874383839656)*co.2

  norm_num at e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate2 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) (1-phiK)=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (1825*t^16-1600*t^15-8200*t^14-17800*t^13-6950*t^12+60800*t^11+210500*t^10+378600*t^9+476900*t^8+378600*t^7+210500*t^6+60800*t^5-6950*t^4-17800*t^3-8200*t^2-1600*t+1825:ℚ)=0 ∧ (400*t^16-1000*t^15+4900*t^14+11600*t^13+16150*t^12-45200*t^11-134100*t^10-235200*t^9-267425*t^8-235200*t^7-134100*t^6-45200*t^5+16150*t^4+11600*t^3+4900*t^2-1000*t+400:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (2924973904533203125:ℚ)*(1)=0 := by
    linear_combination (109068122864640*t^15-283557090763648*t^14+1338258216675776*t^13+3124952240570848*t^12+3682318826076256*t^11-13049264540713888*t^10-35593534009571296*t^9-56866957407034648*t^8-62493060003269704*t^7-51125500638379988*t^6-26587838914638496*t^5-5910522751274898*t^4+5739708911465576*t^3+3660366119005448*t^2+1179354271312256*t+1300584160747157)*co.1+(-497623310569920*t^15+485943441642904*t^14+2306609200676080*t^13+4380841224012612*t^12+1105612564320520*t^11-17268943736049836*t^10-55104295140552192*t^9-93894175222249015*t^8-111802792757742976*t^7-81036689390079260*t^6-38988977586826312*t^5-9905954621842096*t^4+5403013737023280*t^3+5961686745374912*t^2+3267831599936720*t+1378519527924104)*co.2

  norm_num at e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate3 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) (-3+2*phiK)=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (3425*t^16+16600*t^15+41200*t^14+18800*t^13-102550*t^12-202800*t^11-136500*t^10+82400*t^9+250100*t^8+82400*t^7-136500*t^6-202800*t^5-102550*t^4+18800*t^3+41200*t^2+16600*t+3425:ℚ)=0 ∧ (-800*t^16-11400*t^15-22900*t^14-12600*t^13+73350*t^12+122000*t^11+73900*t^10-55800*t^9-115825*t^8-55800*t^7+73900*t^6+122000*t^5+73350*t^4-12600*t^3-22900*t^2-11400*t-800:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (10500581376663185958025390625:ℚ)*(1)=0 := by
    linear_combination (-197686293952946772427520*t^15-2625266099620034000178624*t^14-2920670938297372052874144*t^13+2372509333736128133106080*t^12+20186060769331511693693456*t^11+10878179447372081085429216*t^10-11818168732265894207740688*t^9-24715505898628674612548168*t^8-7314977584255348837436240*t^7+16942389532188657264659092*t^6+25559760867171607158541632*t^5+5604418742193050350855686*t^4-12073232644184807133739024*t^3-13599748816209202469762320*t^2+4179198051189940838588136*t+4971485697319412266179521)*co.1+(-846344445986053369455320*t^15-3281002733220655576397464*t^14-6178339445532968720768760*t^13+4996516938627739025729588*t^12+28614933396248103395597440*t^11+22247485909575817962283676*t^10-15744293715136251888790848*t^9-43895229312371515814309035*t^8-28008153597364484274991024*t^7+45572345716824563658859420*t^6+43982494859654416116288832*t^5-56450518112885290846384*t^4-20914365463056525478565400*t^3-17304962347004300619562112*t^2+4792658379353282470477480*t+8158446420819751317049336)*co.2

  norm_num at e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate4 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) (-1-2*phiK)=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (2625*t^16+1000*t^15-6000*t^14+42000*t^13+10250*t^12+110000*t^11+161500*t^10+148000*t^9+296500*t^8+148000*t^7+161500*t^6+110000*t^5+10250*t^4+42000*t^3-6000*t^2+1000*t+2625:ℚ)=0 ∧ (800*t^16-6200*t^15-22500*t^14+35000*t^13-76250*t^12-19600*t^11-64100*t^10-205000*t^9-20625*t^8-205000*t^7-64100*t^6-19600*t^5-76250*t^4+35000*t^3-22500*t^2-6200*t+800:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (13028311247759102706559315750390625:ℚ)*(1)=0 := by
    linear_combination (101051034278811293810950468864*t^15-928134143057959726954988225472*t^14-1753132281334329001373201520608*t^13+8779667446234361777833608686496*t^12-15091279397353851074489296343568*t^11+9533600188641321848117319409760*t^10-801454642055387002804821428464*t^9-14849834647605780364772102761096*t^8+38836224504697273175298537313872*t^7-17654977069592372601287756405116*t^6+30533680830540382733899007699008*t^5+16420142592097372916693600167398*t^4-7714311198889999304927656172528*t^3+23660981664106095167069743582416*t^2-12268753981371403679002335090088*t+5794538056271230984864261753377)*co.1+(-331573706227349557817181225960*t^15+349430140798457163724212527560*t^14+1053088837585638103286106396280*t^13-6387542980169033024324857363660*t^12+6051488164671830142780774466560*t^11-10175619454019634432982791310420*t^10-565304803369567618904372017600*t^9+15458143792147097012804658845685*t^8-6330625797385782546665495132880*t^7+41141645353352944539783056741740*t^6+15053533861231116579306528043840*t^5+18897593375508298300353918239760*t^4+25194249681915006638649310833560*t^3-3556740891658426040840164396800*t^2+11872149665867367875024049847960*t-2727938937441098285886714190280)*co.2

  norm_num at e

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

def beta_points : Prop := ∀ x y:K, y^2=x*(x-1)*(x+phiK) →
  x=0 ∨ x=1 ∨ x= -phiK ∨ x=1+phiK ∨ x=1-phiK

private theorem den_of_quart_zero {x:L} (h:quart x=0) : den x=0 := by
  change 4*quart x=0
  rw [h,mul_zero]

private theorem homog_biq {F:Type*} [Field F] {n n' d d' u u' T:F}
    (dn:d≠0) (dn':d'≠0) (eq:u=n/d) (eq':u'=n'/d') (bq:biq (u+u') (u*u') 1 T=0) :
    biq (n*d'+n'*d) (n*n') (d*d') T=0 := by
  have a:= (eq_div_iff dn).mp eq
  have b:= (eq_div_iff dn').mp eq'
  rw [←a,←b]
  dsimp only [biq] at bq ⊢
  linear_combination (d*d')^2*bq

theorem twist_candidates (pts:beta_points) {t s:K} (h:beta*s^2=cubic t) :
    t= -2 ∨ t=phiK ∨ t=1-phiK ∨ t= -3+2*phiK ∨ t= -1-2*phiK := by
  let d:=phiK-3
  have nz:d≠0 := by
    intro e
    have eq:phiK=3 := sub_eq_zero.mp e
    have pp:=phi_square
    rw [eq] at pp; norm_num at pp
  have id : phiK^2*s^2*d=(t+phiK-1)*(t+2)*(t+phiK-1+phiK*d) := by
    dsimp only [d,beta,cubic] at h ⊢
    linear_combination h+(phiK*s^2-phiK*t-2*phiK-2*s^2-t^2+4)*phi_square
  have e:(phiK*s/d)^2=((t+phiK-1)/d)*((t+phiK-1)/d-1)*((t+phiK-1)/d+phiK) := by
    field_simp [nz]
    dsimp only [d] at id ⊢
    linear_combination id
  rcases pts _ _ e with a|a|a|a|a
  all_goals have v:=(div_eq_iff nz).mp a; dsimp only [d] at v
  · exact Or.inr (Or.inr (Or.inl (by linear_combination v)))
  · exact Or.inl (by linear_combination v)
  · exact Or.inr (Or.inl (by linear_combination v-phi_square))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination v+phi_square))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination v-phi_square))))

set_option maxHeartbeats 1200000 in
/-- Eliminate every rational parameter of the quartic cover once the five
abscissae on the real quadratic twist have been determined. -/
theorem rational_quartic_cover (pts:beta_points) {t:ℚ} {v:L}
    (sol:v^2=quart (scalar t*zz)) : t=0 ∨ t=1 ∨ t= -1 := by
  let x:=scalar t*zz
  let n:=numAt t
  let d:=denAt t
  by_cases zero:d=0
  · apply equal_conjugate_roots
    change n*star d=star n*d
    simp [zero]
  have sn : star d≠0 := by simpa using zero
  have non : quart x≠0 := fun h => zero ((denAt_eq t).symm.trans (den_of_quart_zero h))
  obtain ⟨y,yp⟩:=quartic_hessian sol non
  let u:=n/d
  have yp' : y^2=cubic u := yp.trans
    (congrArg₂ (fun (p q:L) => cubic (p/q)) (numAt_eq t) (denAt_eq t))
  have su:star u=star n/star d := star_div₀ ..
  by_cases same:u=star u
  · apply equal_conjugate_roots
    change n*star d=star n*d
    rw [su] at same
    exact (div_eq_div_iff zero sn).mp same
  obtain ⟨a,b,ab,e⟩:=conjugate_twist yp' same
  have bh:=homog_biq zero sn (show u=n/d from rfl) su e
  have h : biq (sumCoord t) (prodCoord t) (denCoord t) a=0 := by
    apply (algebraMap K L).injective
    have lift (S P D T:K) : (algebraMap K L) (biq S P D T)=biq (inc S) (inc P) (inc D) (inc T) := by
      dsimp only [biq]; simp only [inc_map,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
    rw [map_zero,lift,←sumCoord_eq t,←prodCoord_eq t,←denCoord_eq t]
    exact bh
  rcases twist_candidates pts ab with hh|hh|hh|hh|hh
  all_goals rw [hh] at h
  · exact candidate0 h
  · exact candidate1 h
  · exact candidate2 h
  · exact candidate3 h
  · exact candidate4 h

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

private theorem square_complement {F:Type*} [Field F] {a b c s:F} (bn:b≠0) (cn:c≠0)
    (l:s^2=a+b) (eq:a^5+b^5=c^2) : ∃v:F,v^2=quart (a/b) := by
  have sn:s≠0 := by
    intro sz
    have e:a= -b := by rw [sz] at l; linear_combination -l
    rw [e] at eq
    have : c^2=0 := by linear_combination -eq
    exact cn (eq_zero_of_pow_eq_zero this)
  refine ⟨c/(s*b^2),?_⟩
  rw [div_pow,mul_pow,l]
  dsimp [quart]
  have ab:a+b≠0 := fun h => sn (eq_zero_of_pow_eq_zero (l.trans h))
  field_simp [ab,bn]
  linear_combination -eq

theorem fifth_roots_of_unity : zz*zbar=1 ∧ zbar^5=1 := by
  constructor <;> apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    norm_num [zz,zbar,phiK,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]

set_option maxHeartbeats 1200000 in
/-- Return from the quadratic twist to the original primitive integer equation. -/
theorem fifth_pair_square_from_linear_square (pts:beta_points) {x y c:ℤ}
    (xn:x≠0) (yn:y≠0) (cn:c≠0) (cop:IsCoprime x y) (eq:x^5+y^5=c^2)
    (cover:∃s:L,s^2=(x:L)+zz*(y:L)) : False := by
  obtain ⟨s,sc⟩:=cover
  have e: (x:L)^5+(y:L)^5=(c:L)^2 := by exact_mod_cast eq
  have cyc:=fifth_roots_of_unity
  have zn:zbar≠0 := by intro h; simpa [h] using cyc.1
  have yy : (y:L)≠0 := by exact_mod_cast yn
  have ein : (x:L)^5+(zbar*(y:L))^5=(c:L)^2 := by rwa [mul_pow,cyc.2,one_mul]
  have sbar : (star s)^2=(x:L)+zbar*(y:L) := by
    have ez:star zz=zbar := by apply QuadraticAlgebra.ext <;> simp [zz,zbar]
    simpa [star_add,star_mul',star_pow,ez] using congrArg star sc
  obtain ⟨v,hv⟩:=square_complement (mul_ne_zero zn yy) (by exact_mod_cast cn) sbar ein
  let t:ℚ:=(x:ℚ)/(y:ℚ)
  have ht : scalar t*zz=(x:L)/(zbar*(y:L)) := by
    change ((t:ℚ):L)*zz=_
    dsimp only [t]; push_cast
    field_simp [zn,yy]
    first | exact cyc.1 | linear_combination cyc.1
  rw [←ht] at hv
  have qy:(y:ℚ)≠0 := by exact_mod_cast yn
  rcases rational_quartic_cover pts hv with z|one|neg
  · exact xn (by exact_mod_cast (div_eq_zero_iff.mp z).resolve_right qy)
  · have same:x=y := by exact_mod_cast (div_eq_one_iff_eq qy).mp one
    subst y
    have unit:IsUnit x := cop.isRelPrime dvd_rfl dvd_rfl
    have xs:=Int.isUnit_iff.mp unit
    have red:=congrArg (fun t:ℤ => (t:ZMod 16)) eq
    push_cast at red
    have impossible : ∀ a b:ZMod 16, a=1 ∨ a= -1 → a^5+a^5≠b^2 := by decide
    apply impossible (x:ZMod 16) (c:ZMod 16) _ red
    rcases xs with h|h <;> subst x <;> norm_num
  · have same:x= -y := by exact_mod_cast (show (x:ℚ)= -(y:ℚ) by have z:=(div_eq_iff qy).mp neg; linear_combination z)
    rw [same] at eq
    exact cn (eq_zero_of_pow_eq_zero (by linear_combination -eq : c^2=0))

theorem fifth_pair_fourth_from_linear_square (pts:beta_points) {x y c:ℤ}
    (xn:x≠0) (yn:y≠0) (cn:c≠0) (cop:IsCoprime x y) (eq:x^5+y^5=c^4)
    (cover:∃s:L,s^2=(x:L)+zz*(y:L)) : False :=
  fifth_pair_square_from_linear_square pts xn yn (pow_ne_zero 2 cn) cop
    (by simpa only [←pow_mul] using eq) cover

end BealLayers.QuinticTransfer

namespace BealLayers.Golden

def iphiG : G := ⟨-1,1⟩
theorem phi_inverse : phiG*iphiG=1 := by decide

def GClass (x:G) := ∃ w:G, x=w^2 ∨ x= -w^2 ∨ x=phiG*w^2 ∨ x= -phiG*w^2

private theorem undo {x:G} (i:Bool) (rep:GClass ((if i then phiG else iphiG)*x)) : GClass x := by
  have kill (w:G) : phiG*(iphiG*w)=w := by rw [←mul_assoc,phi_inverse,one_mul]
  have kill' (w:G) : iphiG*(phiG*w)=w := by rw [←mul_assoc,mul_comm iphiG,phi_inverse,one_mul]
  cases i
  · obtain ⟨w,h|h|h|h⟩ := rep
    · change iphiG*x=w^2 at h
      refine ⟨w,?_⟩; right; right; left
      rw [←kill x,h]
      try ring
    · change iphiG*x=-w^2 at h
      refine ⟨w,?_⟩; right; right; right
      rw [←kill x,h]
      try ring
    · change iphiG*x=phiG*w^2 at h
      refine ⟨phiG*w,?_⟩; left
      rw [←kill x,h]
      try ring
    · change iphiG*x=-phiG*w^2 at h
      refine ⟨phiG*w,?_⟩; right; left
      rw [←kill x,h]
      try ring
  · obtain ⟨w,h|h|h|h⟩ := rep
    · change phiG*x=w^2 at h
      refine ⟨iphiG*w,?_⟩; right; right; left
      rw [←kill' x,h]
      linear_combination -(iphiG*w^2)*phi_inverse
    · change phiG*x=-w^2 at h
      refine ⟨iphiG*w,?_⟩; right; right; right
      rw [←kill' x,h]
      linear_combination (iphiG*w^2)*phi_inverse
    · change phiG*x=phiG*w^2 at h
      refine ⟨w,?_⟩; left
      rw [←kill' x,h]
      linear_combination w^2*phi_inverse
    · change phiG*x=-phiG*w^2 at h
      refine ⟨w,?_⟩; right; left
      rw [←kill' x,h]
      linear_combination -w^2*phi_inverse
private theorem shrinks {a b:ℤ} (big:1 < |b|) (norm:|a^2+a*b-b^2|=1) :
    |a| < |b| ∨ |a+b| < |b| := by
  by_contra! bad
  have strong : 2 * |b| ≤ |a| ∨ 2 * |b| ≤ |a+b| := by
    simp only [abs_eq_max_neg] at *; omega
  have prod : 2 * |b| * |b| ≤ |a| * |a+b| := by
    rcases strong with s|s
    · exact mul_le_mul s bad.2 (abs_nonneg _) (abs_nonneg _)
    · have e := mul_le_mul bad.1 s (by positivity) (abs_nonneg _)
      linarith only [e]
  have upper : |a| * |a+b|≤b^2+1 := by
    rw [←abs_mul,show a*(a+b)=b^2+(a^2+a*b-b^2) by ring]
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg (sq_nonneg b),norm])
  have two : 2 ≤ |b| := by omega
  nlinarith only [prod,upper,sq_abs b,mul_nonneg (sub_nonneg.mpr two) (show 0 ≤ |b|+2 by positivity)]

private theorem small {x:G} (bd:|x.im|≤1) (hn:|x.norm|=1) : GClass x := by
  obtain ⟨a,b⟩ := x
  change |b|≤1 at bd
  rw [golden_norm] at hn
  change |a^2+a*b-b^2|=1 at hn
  have bs : -1≤b ∧ b≤1 := abs_le.mp bd
  have as' : -2≤a ∧ a≤2 := by
    have nb : a^2+a*b-b^2≤1 := le_trans (le_abs_self _) hn.le
    obtain ⟨bl,bu⟩ := bs
    interval_cases b <;> constructor <;>
      first
      | (by_contra! h; have neg : a≤ -3 := by omega
         nlinarith only [nb,neg,mul_nonneg_of_nonpos_of_nonpos (show a+3≤0 by omega) (show a-2≤0 by omega)])
      | (by_contra! h; have pos : 3≤a := by omega
         nlinarith only [nb,pos,mul_nonneg (show 0≤a-3 by omega) (show 0≤a+2 by omega)])
  obtain ⟨al,au⟩ := as'
  obtain ⟨bl,bu⟩ := bs
  interval_cases a <;> interval_cases b <;> norm_num at hn
  all_goals first
    | (refine ⟨1,?_⟩; decide)
    | (refine ⟨phiG,?_⟩; decide)
    | (refine ⟨iphiG,?_⟩; decide)

theorem golden_unit_class {x:G} (h : IsUnit x) : GClass x := by
  have nunit := h.map QuadraticAlgebra.norm
  have hn : |x.norm|=1 := by rcases Int.isUnit_iff.mp nunit with hh|hh <;> simp [hh]
  generalize he : x.im.natAbs=n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases base : |x.im|≤1
    · exact small base hn
    have shrink (u : G) (un : IsUnit u) (lt : |(u*x).im| < |x.im|) : GClass (u*x) := by
      have hh := un.mul h
      have nabs : |(u*x).norm|=1 := by rcases Int.isUnit_iff.mp (hh.map QuadraticAlgebra.norm) with e|e <;> simp [e]
      apply ih (u*x).im.natAbs ?_ hh (hh.map QuadraticAlgebra.norm) nabs rfl
      rw [←he]; exact_mod_cast (show ((u*x).im.natAbs:ℤ)<(x.im.natAbs:ℤ) by simpa only [Int.natCast_natAbs] using lt)
    have uu : IsUnit phiG := isUnit_iff_exists_inv.mpr ⟨iphiG,phi_inverse⟩
    have iv : IsUnit iphiG := isUnit_iff_exists_inv.mpr ⟨phiG,(mul_comm ..).trans phi_inverse⟩
    rcases shrinks (lt_of_not_ge base) (by rwa [←golden_norm x]) with left|right
    · exact undo false (shrink iphiG iv (by simpa [iphiG,QuadraticAlgebra.im_mul] using left))
    · exact undo true (shrink phiG uu (by simpa [phiG,QuadraticAlgebra.im_mul] using right))

end BealLayers.Golden

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

def numB (a b:G) := (a^2+phiG*b^2)^2
def denB (a b:G) := 4*a*b*(a-b)*(a+phiG*b)

def bDup (x:K) := (x^2+phiK)^2/(4*x*(x-1)*(x+phiK))
def bListed (x:K) := x=0 ∨ x=1 ∨ x= -phiK ∨ x=1+phiK ∨ x=1-phiK

theorem beta_gcd {a b g:G} (cop:IsRelPrime a b) (dd:g∣denB a b) (nn:g∣numB a b) : g∣4 := by
  let N := numB a b
  let D := a*b*(a-b)*(a+phiG*b)
  have four : denB a b=4*D := by dsimp [denB,D]; ring
  rw [four] at dd
  let A := (-6+3*phiG)*a*b^2+(10-6*phiG)*a^2*b+a^3
  let B := (3-3*phiG)*b^3+(3-2*phiG)*a*b^2+(-10+5*phiG)*a^2*b+(-10+6*phiG)*a^3
  let C := (2-phiG)*b^3+(42-26*phiG)*a*b^2+(-39+24*phiG)*a^2*b
  let E := (-26+16*phiG)*b^3+(-40+25*phiG)*a*b^2+(21-13*phiG)*a^2*b+(39-24*phiG)*a^3
  have p2 := phiG_square
  have p3 : phiG^3=2*phiG+1 := by linear_combination (phiG+1)*p2
  have aa : a^7=A*N+B*D := by
    dsimp [A,B,N,D,numB]; ring_nf; rw [p2,p3] <;> ring
  have bb : b^7=C*N+E*D := by
    dsimp [C,E,N,D,numB]; ring_nf; rw [p2,p3] <;> ring
  obtain ⟨s,t,st⟩ := (cop.isCoprime.pow_left (m:=7)).pow_right (n:=7)
  have ng : g∣(4*s*A+4*t*C)*N := dvd_mul_of_dvd_right nn _
  have dg : g∣(s*B+t*E)*(4*D) := dvd_mul_of_dvd_right dd _
  have e : (4*s*A+4*t*C)*N+(s*B+t*E)*(4*D)=4 := by
    linear_combination 4*st-4*s*aa-4*t*bb
  exact e ▸ dvd_add ng dg

theorem beta_dup_fraction {x:K} {a b:G} (b0:b≠0) (rep:x=embed a/embed b) :
    bDup x=embed (numB a b)/embed (denB a b) := by
  have bb := mt embed_zero_iff.mp b0
  have nd : embed (numB a b)=(x^2+phiK)^2*(embed b)^4 := by
    rw [rep]; dsimp [numB]; simp only [map_pow,map_add,map_mul,embed_phi]
    field_simp [bb] <;> ring
  have dd : embed (denB a b)=4*x*(x-1)*(x+phiK)*(embed b)^4 := by
    rw [rep]; dsimp [denB]; simp only [map_pow,map_add,map_mul,map_sub,map_ofNat,embed_phi]
    field_simp [bb] <;> ring
  rw [nd,dd,mul_div_mul_right _ _ (pow_ne_zero _ bb)]; rfl

theorem reduced_pair_multiple {p q a b:G} (q0:q≠0) (b0:b≠0)
    (cop:IsRelPrime a b) (eq:embed p/embed q=embed a/embed b) :
    ∃g:G, p=g*a ∧ q=g*b := by
  have e : p*b=a*q := embed_injective (by
    simpa only [map_mul] using (div_eq_div_iff (mt embed_zero_iff.mp q0) (mt embed_zero_iff.mp b0)).mp eq)
  have bd : b∣q := cop.symm.dvd_of_dvd_mul_left (e ▸ dvd_mul_left _ _)
  obtain ⟨g,qg⟩ := bd
  refine ⟨g,?_,by simpa [mul_comm] using qg⟩
  apply mul_right_cancel₀ b0
  rw [e,qg]; ring

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

noncomputable def rootV (s:Bool) : ℝ := (1+(if s then Real.sqrt 5 else -Real.sqrt 5))/2

theorem root_sq (s:Bool) : (rootV s)^2=1+rootV s := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  cases s <;> dsimp [rootV] <;> nlinarith only [h]

theorem root_sizes : 1≤rootV true ∧ (3:ℝ)/5≤ -rootV false ∧ -rootV false≤2/3 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hp := Real.sqrt_nonneg (5:ℝ)
  have l : 11/5≤Real.sqrt 5 := by nlinarith
  have u : Real.sqrt 5≤7/3 := by nlinarith
  dsimp [rootV]; exact ⟨by linarith,by linarith,by linarith⟩

noncomputable def valK (s:Bool) : K →+* ℝ where
  toFun x := x.re+x.im*rootV s
  map_zero' := by simp
  map_one' := by simp only [show (1:K).re=1 by rfl,show (1:K).im=0 by rfl,Rat.cast_one,Rat.cast_zero,zero_mul,add_zero]
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    linear_combination (-(x.im:ℝ)*(y.im:ℝ))*(root_sq s)

noncomputable def valG (s:Bool) : G →+* ℝ := (valK s).comp embed

@[simp] theorem val_phi (s:Bool) : valK s phiK=rootV s := by simp [valK,phiK]
@[simp] theorem valG_phi (s:Bool) : valG s phiG=rootV s := by simp [valG]

theorem val_norm (a:G) : valG true a*valG false a=(a.norm:ℝ) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  rw [golden_norm]
  simp [valG,valK,embed,rootV]
  linear_combination -(a.im:ℝ)^2*sq/4

theorem val_conj (s:Bool) (a:G) : valG s (star a)=valG (!s) a := by
  cases s <;> simp [valG,valK,embed,rootV] <;> ring

noncomputable def archH (s:Bool) (a b:G) := max |valG s a| |valG s b|
noncomputable def pairH (a b:G) := archH true a b*archH false a b

theorem pair_norm_le (a b:G) : |(a.norm:ℝ)|≤pairH a b ∧ |(b.norm:ℝ)|≤pairH a b := by
  constructor <;> rw [←val_norm,abs_mul]
  · exact mul_le_mul (le_max_left ..) (le_max_left ..) (abs_nonneg _) ((abs_nonneg _).trans (le_max_left ..))
  · exact mul_le_mul (le_max_right ..) (le_max_right ..) (abs_nonneg _) ((abs_nonneg _).trans (le_max_right ..))

theorem pair_mul (g a b:G) : pairH (g*a) (g*b)=|(g.norm:ℝ)| * pairH a b := by
  have e (s:Bool) : archH s (g*a) (g*b)=|valG s g| * archH s a b := by
    dsimp [archH]
    rw [map_mul,map_mul,abs_mul,abs_mul,mul_max_of_nonneg _ _ (abs_nonneg (valG s g))]
  rw [pairH,e,e,pairH,←val_norm,abs_mul]; ring

private theorem neg_place (x y:ℝ) (pt:y^2=x*(x-1)*(x+rootV false)) :
    (max |x| 1)^2≤5*|x^2+rootV false| := by
  let t := -rootV false
  obtain ⟨_,lo,hi⟩ := root_sizes
  change 3/5≤t at lo
  change t≤2/3 at hi
  have rel : t^2=1-t := by dsimp [t]; rw [neg_sq,root_sq]; ring
  have sign : 0≤x*(x-1)*(x-t) := by dsimp [t]; rw [sub_neg_eq_add,←pt]; positivity
  have xp : 0≤x := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg neg (by linarith : x-1<0)) (by linarith : x-t<0)
    linarith
  rw [abs_of_nonneg xp]
  rcases le_total 1 x with big|small
  · rw [max_eq_left big]
    have x2 : 1≤x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr big) (show 0≤x+1 by linarith)]
    have lower := le_abs_self (x^2+rootV false)
    dsimp [t] at hi; linarith
  · rcases eq_or_lt_of_le small with e|lt
    · subst x
      rw [max_self,one_pow]; have h := le_abs_self (1+rootV false)
      dsimp [t] at hi; linarith
    · have xt : x≤t := by
        by_contra! high
        have xx : 0<x := by linarith
        have bad := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg xx (sub_neg.mpr lt)) (sub_pos.mpr high)
        linarith
      have xx := pow_le_pow_left₀ xp xt 2
      rw [max_eq_right small,one_pow]
      have low := neg_abs_le (x^2+rootV false)
      dsimp [t] at lo rel; linarith

theorem gauss_arch {a b:G} {x y:K} (b0:b≠0) (rep:x=embed a/embed b)
    (pt:y^2=x*(x-1)*(x+phiK)) : pairH a b^4≤25*|((numB a b).norm:ℝ)| := by
  have first : (archH true a b)^2≤valG true a^2+rootV true*valG true b^2 := by
    have phi := root_sizes.1
    dsimp [archH]
    rcases le_total |valG true a| |valG true b| with lt|lt
    · rw [max_eq_right lt,sq_abs]; nlinarith only [mul_nonneg (sub_nonneg.mpr phi) (sq_nonneg (valG true b)),sq_nonneg (valG true a)]
    · rw [max_eq_left lt,sq_abs]; nlinarith only [mul_nonneg (by linarith : 0≤rootV true) (sq_nonneg (valG true b))]
  have pt' := congrArg (valK false) pt
  simp only [map_pow,map_mul,map_sub,map_one,map_add,val_phi] at pt'
  have rpt := congrArg (valK false) rep
  change valK false x=valK false (embed a/embed b) at rpt
  rw [map_div₀] at rpt
  change valK false x=valG false a/valG false b at rpt
  let B:=valG false b
  let X:=valK false x
  have B0 : B≠0 := by simpa only [B,valG,RingHom.comp_apply,map_zero] using (valK false).injective.ne (mt embed_zero_iff.mp b0)
  have eqA : valG false a=X*B := ((eq_div_iff B0).mp rpt).symm
  have neg := neg_place X (valK false y) pt'
  have second : (archH false a b)^2≤5*|valG false a^2+rootV false*valG false b^2| := by
    change (max |valG false a| |B|)^2≤5*|valG false a^2+rootV false*B^2|
    rw [eqA,abs_mul]
    have maxe : max (|X| * |B|) |B|=max |X| 1*|B| := by
      rw [max_mul_of_nonneg _ _ (abs_nonneg B),one_mul]
    have fac : (X*B)^2+rootV false*B^2=(X^2+rootV false)*B^2 := by ring
    rw [maxe,mul_pow,sq_abs,fac,abs_mul,abs_of_nonneg (sq_nonneg B)]
    nlinarith only [mul_le_mul_of_nonneg_right neg (sq_nonneg B)]
  have l1 := pow_le_pow_left₀ (sq_nonneg (archH true a b)) first 2
  have l2 := pow_le_pow_left₀ (sq_nonneg (archH false a b)) second 2
  dsimp [pairH]
  rw [←val_norm,abs_mul]
  simp only [numB,map_pow,map_add,map_mul,valG_phi,abs_pow,sq_abs]
  have fin := mul_le_mul l1 l2 (sq_nonneg _) (sq_nonneg _)
  rw [mul_pow,sq_abs] at fin
  nlinarith only [fin]

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden
open BetaHeight

theorem golden_positive_unit_square {e:G} (he:IsUnit e)
    (pos:0<valG true e) (neg:0<valG false e) : ∃ w:G,e=w^2 := by
  obtain ⟨w,h|h|h|h⟩ := golden_unit_class he
  · exact ⟨w,h⟩
  · rw [h,map_neg,map_pow] at pos
    nlinarith [sq_nonneg (valG true w)]
  · rw [h,map_mul,valG_phi,map_pow] at neg
    have non := mul_nonpos_of_nonpos_of_nonneg (show rootV false≤0 by linarith [root_sizes.2.1]) (sq_nonneg (valG false w))
    linarith
  · rw [h,map_mul,map_neg,valG_phi,map_pow] at pos
    have non := mul_nonpos_of_nonpos_of_nonneg (show -rootV true≤0 by linarith [root_sizes.1]) (sq_nonneg (valG true w))
    linarith

theorem golden_positive_fourth {α:G} (cp:IsRelPrime α (star α)) {b:ℤ}
    (eq:α.norm=b^4) (pp:0<valG true α) (pn:0<valG false α) :
    ∃w:G, α=w^4 ∨ α=phiG^2*w^4 := by
  have fac : α*star α=(b:G)^4 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,eq,map_pow,algebraMap_int_eq]
    rfl
  let := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨t,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cp) fac
  have upos (s:Bool) (p:0<valG s α) : 0<valG s (u:G) := by
    rw [←hu,map_mul,map_pow] at p
    exact pos_of_mul_pos_right p (by positivity)
  obtain ⟨v,hv⟩ := golden_positive_unit_square u.isUnit (upos true pp) (upos false pn)
  have vu : IsUnit v := isUnit_of_dvd_unit (show v∣(u:G) from hv ▸ ⟨v,by ring⟩) u.isUnit
  obtain ⟨r,h|h|h|h⟩ := golden_unit_class vu
  all_goals refine ⟨t*r,?_⟩
  all_goals rw [←hu,hv,h]
  all_goals first | (left;solve | ring) | (right;ring)

end BealLayers.Golden

namespace BealLayers.Golden.FourthTransfer
open BealLayers.Golden BealLayers.Golden.BetaHeight

def ram : G := phiG+2

theorem ram_norm : ram.norm=5 := by decide
theorem ram_over_five : ram∣(5:G) := ⟨3-phiG,by dsimp [ram]; linear_combination phiG_square⟩

theorem ram_prime : Prime ram := by
  apply irreducible_iff_prime.mp
  apply irreducible_iff.mpr
  refine ⟨?_,?_⟩
  · intro h
    have u := h.map QuadraticAlgebra.norm
    rw [ram_norm] at u
    exact (by decide : ¬IsUnit (5:ℤ)) u
  · intro a b e
    have f := congrArg QuadraticAlgebra.norm e
    rw [ram_norm,map_mul] at f
    have ip : Irreducible (5:ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_five).irreducible
    exact (ip.isUnit_or_isUnit f).imp QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
      QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr

theorem cd_coprime {C D t:G} {x y k:ℤ} (cp:IsCoprime x y) (five:¬(5:ℤ)∣x+y)
    (c0:C≠0) (yk:y=4*k) (prod:C*D= -ram*(k:G)^2) (diff:C-D=t)
    (power:t^2=(x:G)^2+(phiG-1)*x*y+(y:G)^2) : IsRelPrime C D := by
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors c0).mpr
  intro p pC pD pr
  have irr := pr.irreducible
  have pt : p∣t := diff ▸ dvd_sub pC pD
  have pA := (dvd_pow pt (by decide : (2:ℕ)≠0)).trans (dvd_of_eq power)
  have dvd : p∣ram*(k:G)^2 := by
    have m := prod ▸ dvd_mul_of_dvd_left pC D
    simpa only [neg_mul,dvd_neg] using m
  rcases pr.dvd_mul.mp dvd with rb|kk
  · have p5 := rb.trans ram_over_five
    have pr3 : p∣phiG-3 := by
      convert dvd_sub rb p5 using 1
      dsimp [ram]; ring
    have pq : p∣(x+y:G)^2 := by
      convert dvd_sub pA (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pr3 (x:G)) (y:G)) using 1
      ring
    have lin := pr.dvd_of_dvd_pow pq
    have ci : IsCoprime (5:ℤ) (x+y) := Int.isCoprime_iff_nat_coprime.mpr
      (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => five (Int.natAbs_dvd_natAbs.mp h)))
    have cg := ci.map (Int.castRingHom G)
    exact irr.not_isUnit (cg.isRelPrime (by simpa using p5) (by simpa using lin))
  · have pk := pr.dvd_of_dvd_pow kk
    have py : p∣(y:G) := by rw [yk,Int.cast_mul]; exact dvd_mul_of_dvd_right pk _
    have px : p∣(x:G)^2 := by
      convert dvd_sub (dvd_sub pA (dvd_pow py (by decide : (2:ℕ)≠0))) (dvd_mul_of_dvd_right py ((phiG-1)*x)) using 1
      ring
    exact irr.not_isUnit ((cp.map (Int.castRingHom G)).isRelPrime (pr.dvd_of_dvd_pow px) py)

private theorem positive_root {C F:G} (cop:IsRelPrime C F) {k:G} (sq:C*F=k^2)
    (pos:∀s:Bool,0<valG s C) : IsSquare C := by
  letI := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨u,t,eq⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cop) sq
  have up (s:Bool) : 0<valG s (t:G) := by
    have v := pos s
    rw [←eq,map_mul,map_pow] at v
    exact pos_of_mul_pos_right v (sq_nonneg _)
  obtain ⟨w,tw⟩ := golden_positive_unit_square t.isUnit (up true) (up false)
  exact ⟨u*w,by rw [←eq,tw]; ring⟩

private theorem ram_not_square_one {C U:G} (mod4:(4:G)∣C-1) : C≠ram*U^2 := by
  rintro rfl
  obtain ⟨k,hk⟩ := mod4
  have hr := congrArg QuadraticAlgebra.re hk
  have hi := congrArg QuadraticAlgebra.im hk
  simp [ram,phiG,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,
    show (1:G).re=1 by rfl,show (1:G).im=0 by rfl] at hr hi
  have r := congrArg (fun n:ℤ => (n:ZMod 4)) hr
  have i := congrArg (fun n:ℤ => (n:ZMod 4)) hi
  push_cast at r i
  rw [show (4:ZMod 4)=0 by decide,zero_mul] at r i
  have cert : ∀ u v:ZMod 4,
    2*(u*u+v*v)+(u*v+v*u+v*v)-1=0 →
    (u*u+v*v)+3*(u*v+v*u+v*v)=0 → False := by decide
  exact cert (U.re:ZMod 4) (U.im:ZMod 4) (by linear_combination r) (by linear_combination i)

theorem cd_square {C D:G} {k:ℤ} (cop:IsRelPrime C D) (prod:C*D= -ram*(k:G)^2)
    (mod4:(4:G)∣C-1) (pos:∀s:Bool,0<valG s C) : IsSquare C := by
  have non : ram≠0 := ram_prime.ne_zero
  have mark : ram∣C*D := ⟨-(k:G)^2,by rw [prod];ring⟩
  rcases ram_prime.dvd_mul.mp mark with m|m
  · obtain ⟨A,hA⟩ := m
    have Apos (s:Bool) : 0<valG s A := by
      have h := pos s
      rw [hA,map_mul] at h
      have base : 0<valG s ram := by
        simp only [ram,map_add,map_ofNat,valG_phi]
        cases s <;> linarith [root_sizes.1,root_sizes.2.2]
      exact pos_of_mul_pos_right h base.le
    have sq : A*(-D)=(k:G)^2 := by apply mul_left_cancel₀ non; rw [hA] at prod; linear_combination -prod
    have ac : IsRelPrime A (-D) := (cop.of_dvd_left (hA ▸ dvd_mul_left A ram)).neg_right
    obtain ⟨u,hu⟩ := positive_root ac sq Apos
    exact False.elim (ram_not_square_one (U:=u) mod4 (by rw [hA,hu,pow_two]))
  · obtain ⟨B,hB⟩ := m
    have sq : C*(-B)=(k:G)^2 := by apply mul_left_cancel₀ non; rw [hB] at prod; linear_combination -prod
    have bc : IsRelPrime C (-B) := (cop.of_dvd_right (hB ▸ dvd_mul_left B ram)).neg_right
    exact positive_root bc sq pos

end BealLayers.Golden.FourthTransfer

namespace BealLayers.Golden.FourthTransfer
open BealLayers.Golden

private theorem unramified_factor_vectors {F H:G} {x y k:ℤ} (yk:y=4*k) (kn:k≠0)
    (cop:IsRelPrime F H) (prod:F*H=(k:G)^2)
    (sum:F-ram*H=(x:G)+2*(phiG-1)*k) :
    ∃ (e:Gˣ) (U V:G), (x:G)=(e:G)*(U^2-V^2) ∧
      (y:G)=(e:G)*(2*U*V+(phiG-1)*V^2) := by
  let := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨u,e,eu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cop) prod
  have uk : u^2∣(k:G)^2 := by
    refine ⟨(e:G)*H,?_⟩
    rw [←prod,←eu]; ring
  obtain ⟨l,ul⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp uk
  let j : G := (↑e⁻¹:G)*l
  have kj : (k:G)=(e:G)*u*j := by
    rw [ul]; dsimp [j]
    calc u*l = ((e:G)*(↑e⁻¹:G))*(u*l) := by simp
         _ = _ := by ring
  have f0 : F≠0 := by
    intro z; have nk : (k:G)≠0 := by exact_mod_cast kn
    exact (pow_ne_zero 2 nk) (by simpa [z] using prod.symm)
  have hh : H=(e:G)*j^2 := by
    apply mul_left_cancel₀ f0
    rw [prod,kj,←eu];ring
  have rel : (phiG-1)^2-4= -ram := by dsimp [ram];linear_combination phiG_square
  refine ⟨e,u-(phiG-1)*j,2*j,?_,?_⟩
  · rw [←eu,hh,kj] at sum
    linear_combination -sum-(e:G)*j^2*rel
  · rw [yk,Int.cast_mul,kj];ring

/-- A primitive square-output solution with the normalized local square
class yields an integral cyclotomic square up to a golden unit. -/
theorem golden_square_associated_vectors {x y:ℤ} {t:G} (cp:IsCoprime x y)
    (five:¬(5:ℤ)∣x+y) (yn:y≠0) (xm:x%4=1) (ym:y%4=0)
    (mark:(⟨x^2+y^2-x*y,x*y⟩:G)=t^2) (tmod:(2:G)∣t-1) :
    ∃ (e:Gˣ) (U V:G), (x:G)=(e:G)*(U^2-V^2) ∧
      (y:G)=(e:G)*(2*U*V+(phiG-1)*V^2) := by
  obtain ⟨k,yk⟩ : ∃k:ℤ,y=4*k := ⟨y/4,by omega⟩
  obtain ⟨l,xl⟩ : ∃l:ℤ,x=1+4*l := ⟨x/4,by omega⟩
  obtain ⟨h,th⟩ := tmod
  have kn : k≠0 := fun z => yn (by rw [yk,z,mul_zero])
  let m : G := (x:G)+2*(phiG-1)*k
  let C : G := 1+2*(l:G)+(phiG-1)*k+h
  let D := C-t
  have plus : C+D=m := by dsimp [D,C,m];rw [xl];push_cast;linear_combination -th
  have diff : C-D=t := by dsimp [D];ring
  have power : t^2=(x:G)^2+(phiG-1)*x*y+(y:G)^2 := by
    rw [←mark]; ext <;> simp [phiG,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      show (1:G).re=1 by rfl,show (1:G).im=0 by rfl] <;> ring
  have prod : C*D= -ram*(k:G)^2 := by
    have ds : 4*(C*D)=(C+D)^2-(C-D)^2 := by ring
    rw [plus,diff,power] at ds
    dsimp [m] at ds
    rw [yk] at ds
    push_cast at ds
    apply mul_left_cancel₀ (show (4:G)≠0 by norm_num)
    dsimp [ram]; linear_combination ds+4*(k:G)^2*phiG_square
  have rn := ram_prime.ne_zero
  have nz : C*D≠0 := by
    rw [prod];exact mul_ne_zero (neg_ne_zero.mpr rn) (pow_ne_zero _ (by exact_mod_cast kn))
  have co := cd_coprime cp five (left_ne_zero_of_mul nz) yk prod diff power
  have markRam : ram∣C*D := ⟨-(k:G)^2,by rw [prod];ring⟩
  rcases ram_prime.dvd_mul.mp markRam with cm|dm
  · obtain ⟨E,cE⟩ := cm
    have p : D*(-E)=(k:G)^2 := by apply mul_left_cancel₀ rn;rw [cE] at prod;linear_combination -prod
    have co' : IsRelPrime D (-E) := (co.symm.of_dvd_right (cE ▸ dvd_mul_left E ram)).neg_right
    apply unramified_factor_vectors yk kn co' p
    linear_combination plus-cE
  · obtain ⟨E,dE⟩ := dm
    have p : C*(-E)=(k:G)^2 := by apply mul_left_cancel₀ rn;rw [dE] at prod;linear_combination -prod
    have co' : IsRelPrime C (-E) := (co.of_dvd_right (dE ▸ dvd_mul_left E ram)).neg_right
    apply unramified_factor_vectors yk kn co' p
    linear_combination plus-dE

end BealLayers.Golden.FourthTransfer

/-! Integral formulae for rational two-isogeny descent. -/

namespace BealLayers.RationalTwoDescent

theorem reduced (x : ℚ) : ∃ p q : ℤ, q≠0 ∧ IsRelPrime p q ∧ x=(p:ℚ)/q := by
  exact ⟨x.num,x.den,by exact_mod_cast x.den_ne_zero,
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)).isRelPrime,
    by exact_mod_cast x.num_div_den.symm⟩

theorem integer_square {z : ℚ} {n : ℤ} (h : z^2=(n:ℚ)) : ∃ r : ℤ, r^2=n := by
  obtain ⟨r,hr⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (n:ℚ) from ⟨z,by simpa [pow_two] using h.symm⟩)
  exact ⟨r,by simpa [pow_two] using hr.symm⟩

theorem common_divisor {A B p q d : ℤ} (co : IsRelPrime p q)
    (h1 : d∣p*q) (h2 : d∣p^2+A*p*q+B*q^2) : d∣B := by
  have dq : IsRelPrime d q := by
    intro t td tq
    have tf := td.trans h2
    have t1 : t∣A*p*q := tq.trans (dvd_mul_left q _)
    have t2 : t∣B*q^2 := tq.trans ⟨B*q,by ring⟩
    have tp : t∣p^2 := by
      have ee : (p^2+A*p*q+B*q^2)-B*q^2-A*p*q=p^2 := by ring
      exact ee ▸ dvd_sub (dvd_sub tf t2) t1
    exact co.symm.pow_right tq tp
  have dp := dq.dvd_of_dvd_mul_right h1
  have t1 : d∣p^2 := dp.trans ⟨p,by ring⟩
  have t2 : d∣A*p*q := dp.trans ⟨A*q,by ring⟩
  have db : d∣B*q^2 := by
    have ee : (p^2+A*p*q+B*q^2)-p^2-A*p*q=B*q^2 := by ring
    exact ee ▸ dvd_sub (dvd_sub h2 t1) t2
  exact dq.pow_right.dvd_of_dvd_mul_right db

theorem divisor_square_class {A B : ℤ} {x y : ℚ} (x0 : x≠0) (b0 : B≠0)
    (h : y^2=x*(x^2+A*x+B)) : ∃ d : ℤ, d∣B ∧ ∃ r : ℚ, x=d*r^2 := by
  obtain ⟨p,q,q0,co,rfl⟩ := reduced x
  have qn : (q:ℚ)≠0 := by exact_mod_cast q0
  have p0 : p≠0 := by rintro rfl; simp at x0
  let F := p^2+A*p*q+B*q^2
  have eq : (y*(q:ℚ)^2)^2=(((p*q)*F:ℤ):ℚ) := by
    dsimp [F]; push_cast
    field_simp [qn] at h
    linear_combination (q:ℚ)*h
  obtain ⟨l,s,d,lc,hl,hs⟩ := UniqueFactorizationMonoid.exists_reduced_factors (p*q) (mul_ne_zero p0 q0) F
  have db := common_divisor co (show d∣p*q from ⟨l,hl.symm⟩) ⟨s,hs.symm⟩
  have d0 : d≠0 := by intro z; exact b0 (zero_dvd_iff.mp (z ▸ db))
  have dn : (d:ℚ)≠0 := by exact_mod_cast d0
  obtain ⟨z,hz⟩ := integer_square (z:=y*(q:ℚ)^2/d) (n:=l*s) (by
    rw [div_pow,eq,div_eq_iff (pow_ne_zero _ dn)]
    exact_mod_cast (show (p*q)*F=(l*s)*d^2 by rw [←hl,←hs]; ring))
  obtain ⟨a,u,eu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr lc) hz.symm
  refine ⟨d*(u:ℤ),u.isUnit.mul_right_dvd.mpr db,(a:ℚ)/q,?_⟩
  field_simp [qn]
  rw [←eu] at hl
  exact_mod_cast (show p*q=d*(u:ℤ)*a^2 by linear_combination -hl)

theorem primitive_quartic {A B d c : ℤ} {x y r : ℚ} (x0 : x≠0)
    (h : y^2=x*(x^2+A*x+B)) (dc : d*c=B) (hx : x=d*r^2) :
    ∃ m e w : ℤ, IsRelPrime m e ∧ w^2=d*m^4+A*m^2*e^2+c*e^4 := by
  obtain ⟨m,e,e0,co,hr⟩ := reduced r
  have dn : (d:ℚ)≠0 := by intro z; rw [hx,z,zero_mul] at x0; contradiction
  have mn : (m:ℚ)≠0 := by intro z; rw [hx,hr,z,zero_div] at x0; simp at x0
  have en : (e:ℚ)≠0 := by exact_mod_cast e0
  have sq : (y*(e:ℚ)^3/((d:ℚ)*m))^2 = ((d*m^4+A*m^2*e^2+c*e^4:ℤ):ℚ) := by
    rw [hx,hr,←dc] at h
    push_cast at h ⊢; field_simp [en,mn,dn] at h ⊢
    linear_combination h
  obtain ⟨w,hw⟩ := integer_square sq
  exact ⟨m,e,w,co,hw⟩

end BealLayers.RationalTwoDescent

/-! Descent square classes for the elliptic curves attached to the fifth cyclotomic form. -/
namespace BealLayers.PhiFive
open RationalTwoDescent

def EC (A B : ℤ) (x : ℚ) : Prop := x ≠ 0 ∧ ∃ y : ℚ, y^2=x*(x^2+A*x+B)
def EndClass (x : ℚ) : Prop := (∃ r : ℚ, x=r^2) ∨ ∃ r : ℚ, x=5*r^2

private theorem divisor_bound {B d : ℤ} (db : d∣B) (bp : 0<B) : -B≤d ∧ d≤B := by
  have bd : 0<B.natAbs := Int.natAbs_pos.mpr bp.ne'
  have le := Nat.le_of_dvd bd (Int.natAbs_dvd_natAbs.mpr db)
  omega


set_option maxHeartbeats 1500000 in
private theorem split_divisor {d : ℤ} (dv : d∣125) : ∃ k : ℤ,
    d=k^2 ∨ d=5*k^2 ∨ d= -k^2 ∨ d= -5*k^2 := by
  obtain ⟨l,r⟩ := divisor_bound dv (by decide)
  interval_cases d <;> norm_num at dv
  all_goals first | (refine ⟨1,?_⟩; decide) | (refine ⟨5,?_⟩; decide)

private def odd32 (m : ZMod 32) : Prop := ZMod.castHom (by decide : 2∣32) (ZMod 2) m=1
private instance (m : ZMod 32) : Decidable (odd32 m) := inferInstanceAs (Decidable (_ = _))

private theorem odd32_of_odd {m : ℤ} (hm : Odd m) : odd32 m := by
  obtain ⟨u,hu⟩ := hm
  change ZMod.castHom _ (ZMod 2) (m:ZMod 32)=1
  rw [map_intCast,hu]; push_cast; rw [show (2:ZMod 2)=0 by decide]; ring

private theorem neg_classes {m e z : ℤ} (co : IsRelPrime m e) :
    z^2≠(-1)*m^4+50*m^2*e^2+(-125)*e^4 ∧
    z^2≠(-5)*m^4+50*m^2*e^2+(-25)*e^4 := by
  have prim : odd32 m ∨ odd32 e := by
    rcases Int.even_or_odd m with me|mo
    · rcases Int.even_or_odd e with ee|eo
      · exact False.elim ((by decide : ¬IsUnit (2:ℤ)) (co (even_iff_two_dvd.mp me) (even_iff_two_dvd.mp ee)))
      · exact Or.inr (odd32_of_odd eo)
    · exact Or.inl (odd32_of_odd mo)
  have cert : ∀ m e z : ZMod 32, odd32 m ∨ odd32 e →
      z^2≠(-1)*m^4+50*m^2*e^2+(-125)*e^4 ∧ z^2≠(-5)*m^4+50*m^2*e^2+(-25)*e^4 := by
    decide +kernel
  obtain ⟨c1,c2⟩ := cert m e z prim
  constructor <;> intro h <;> have he := congrArg (fun t : ℤ => (t:ZMod 32)) h <;>
    push_cast at he <;> first | exact c1 he | exact c2 he

theorem first_square_classes {x : ℚ} (pt : EC 50 125 x) : EndClass x := by
  obtain ⟨x0,y,hy⟩ := pt
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (125:ℤ)≠0) hy
  obtain ⟨k,hh⟩ := split_divisor db
  have kill (v c : ℤ) (fac : v*c=125) (hd : d=v*k^2)
      (localTest : ∀ {m e z : ℤ}, IsRelPrime m e → z^2≠v*m^4+50*m^2*e^2+c*e^4) : False := by
    have vx : x=v*((k:ℚ)*r)^2 := by rw [hr,hd]; push_cast; ring
    obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy fac vx
    exact localTest co eqn
  rcases hh with h|h|h|h
  · left; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · right; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · exact (kill (-1) (-125) (by decide) (by rw [h]; ring) (fun co => (neg_classes co).1)).elim
  · exact (kill (-5) (-25) (by decide) h (fun co => (neg_classes co).2)).elim

theorem second_square_classes {x : ℚ} (pt : EC (-25) 125 x) : EndClass x := by
  obtain ⟨x0,y,hy⟩ := pt
  have xp : 0<x := by
    by_contra! h
    have hh : x<0 := lt_of_le_of_ne h x0
    have quad : 0<x^2+(-25:ℤ)*x+125 := by push_cast; nlinarith [sq_nonneg x]
    have ng := mul_neg_of_neg_of_pos hh quad
    norm_num at hy ng; nlinarith [sq_nonneg y]
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (125:ℤ)≠0) hy
  obtain ⟨k,h|h|h|h⟩ := split_divisor db
  · left; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · right; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · rw [hr,h] at xp; push_cast at xp; nlinarith [mul_nonneg (sq_nonneg (k:ℚ)) (sq_nonneg r)]
  · rw [hr,h] at xp; push_cast at xp; nlinarith [mul_nonneg (sq_nonneg (k:ℚ)) (sq_nonneg r)]

theorem positive_of_classes {x : ℚ} (x0 : x≠0) (cls : EndClass x) : 0<x := by
  rcases cls with ⟨r,h⟩|⟨r,h⟩ <;> exact lt_of_le_of_ne (by rw [h]; positivity) (Ne.symm x0)

end BealLayers.PhiFive

/-! The two rational 2-isogenies e↔e′, with the second curve rescaled
by 2 to keep both the numerator and height of a reduced point small. -/

namespace BealLayers.PhiFive

def A : Bool → ℤ | true => 50 | false => -25
def B : Bool → ℤ | true => 125 | false => 125
def h : Bool → ℤ | true => 2 | false => 1

abbrev State := Bool × ℚ
def valid (P : State) := EC (A P.1) (B P.1) P.2
def mapX (i : Bool) (x : ℚ) := (x^2+A i*x+B i)/((h i:ℚ)^2*x)
def iso (P : State) : State := (!P.1,mapX P.1 P.2)
def tors (P : State) : State := (P.1,(B P.1:ℚ)/P.2)

theorem b_pos (i : Bool) : (0:ℚ)<B i := by cases i <;> norm_num [A,B,h]
private theorem h_pos (i : Bool) : (0:ℚ)<h i := by cases i <;> norm_num [A,B,h]
private theorem coeff_a (i : Bool) : (A (!i):ℚ)= -2*A i/(h i:ℚ)^2 := by cases i <;> norm_num [A,B,h]
private theorem coeff_b (i : Bool) : (B (!i):ℚ)=((A i:ℚ)^2-4*B i)/(h i:ℚ)^4 := by cases i <;> norm_num [A,B,h]
private theorem coeff_disc (i : Bool) : (A i:ℚ)^2-4*B i= (if i then 2000 else 125) := by cases i <;> norm_num [A,B,h]

theorem class_of_valid {i : Bool} {x : ℚ} (pt : valid (i,x)) : EndClass x := by
  cases i
  · exact second_square_classes pt
  · exact first_square_classes pt

theorem valid_positive {i : Bool} {x : ℚ} (pt : valid (i,x)) : 0<x :=
  positive_of_classes pt.1 (class_of_valid pt)

private theorem quad_nonzero (i : Bool) (x : ℚ) : x^2+A i*x+B i≠0 := by
  intro z
  have hs : IsSquare ((if i then 2000 else 125):ℚ) := ⟨2*x+A i,by linear_combination -4*z-coeff_disc i⟩
  cases i
  · exact (by norm_num : ¬IsSquare (125:ℕ)) ((Rat.isSquare_natCast_iff (n:=125)).mp hs)
  · exact (by norm_num : ¬IsSquare (2000:ℕ)) ((Rat.isSquare_natCast_iff (n:=2000)).mp hs)

theorem iso_preserves (P : State) (pt : valid P) : valid (iso P) := by
  obtain ⟨i,x⟩ := P
  obtain ⟨x0,y,hy⟩ := pt
  have h0 := (h_pos i).ne'
  refine ⟨div_ne_zero (quad_nonzero i x) (mul_ne_zero (pow_ne_zero 2 h0) x0),
    (x^2-B i)*y/((h i:ℚ)^3*x^2),?_⟩
  change _=mapX i x*((mapX i x)^2+A (!i)*mapX i x+B (!i))
  rw [coeff_a,coeff_b]
  simp only [mapX,div_pow,mul_pow]
  rw [hy]
  field_simp [h0,x0]; ring

theorem tors_preserves {i : Bool} {x : ℚ} (pt : valid (i,x)) : valid (tors (i,x)) := by
  obtain ⟨x0,y,hy⟩ := pt
  refine ⟨div_ne_zero (b_pos i).ne' x0,B i*y/x^2,?_⟩
  change _=(B i/x)*((B i/x)^2+A i*(B i/x)+B i)
  simp only [div_pow,mul_pow]; rw [hy]
  field_simp [x0]; ring

theorem iso_tors (P : State) (pt : valid P) : iso (tors P)=iso P := by
  obtain ⟨i,x⟩ := P
  have x0 : x≠0 := pt.1
  have b0 := (b_pos i).ne'
  have h0 := (h_pos i).ne'
  change (!i,mapX i (B i/x))=(!i,mapX i x)
  congr 1
  dsimp [mapX]; field_simp [x0,b0,h0]; ring

private theorem lift_square {i : Bool} {x q : ℚ} (pt : valid (i,x)) (sq : x=q^2) :
    ∃ R : State, valid R ∧ iso R=(i,x) := by
  obtain ⟨x0,y,hy⟩ := pt
  have q0 : q≠0 := by intro e; exact x0 (by simpa [e] using sq)
  let j := !i
  have ji : (!j)=i := by simp [j]
  have ha : (A i:ℚ)= -2*A j/(h j:ℚ)^2 := ji ▸ coeff_a j
  have hb : (B i:ℚ)=((A j:ℚ)^2-4*B j)/(h j:ℚ)^4 := ji ▸ coeff_b j
  have h0 := (h_pos j).ne'
  let d := (h j:ℚ)^2*y/q
  have dsq : d^2=((h j:ℚ)^2*x-A j)^2-4*B j := by
    dsimp [d]; rw [div_pow,mul_pow,hy,ha,hb,←sq]
    field_simp [h0,x0]; ring
  let r := ((h j:ℚ)^2*x-A j+d)/2
  have rq : r^2+((A j:ℚ)-(h j:ℚ)^2*x)*r+B j=0 := by
    dsimp [r]; linear_combination dsq/4
  have r0 : r≠0 := by intro z; rw [z] at rq; exact (b_pos j).ne' (by simpa using rq)
  refine ⟨(j,r),⟨r0,(h j:ℚ)*q*r,?_⟩,?_⟩
  · change _=r*(r^2+A j*r+B j)
    rw [mul_pow,mul_pow,←sq]; linear_combination -r*rq
  · change (!j,mapX j r)=(i,x)
    rw [ji]; congr 1
    dsimp [mapX]
    field_simp [r0,h0]
    linear_combination rq

/-- Every point has an isogeny predecessor, up to translation by the
nonzero 2-torsion point on its curve. -/
theorem iso_lift (P : State) (pt : valid P) :
    ∃ R : State, valid R ∧ (iso R=P ∨ iso R=tors P) := by
  obtain ⟨i,x⟩ := P
  rcases class_of_valid pt with ⟨q,hq⟩|⟨q,hq⟩
  · obtain ⟨R,hR,e⟩ := lift_square pt hq
    exact ⟨R,hR,Or.inl e⟩
  · have q0 : q≠0 := by intro z; exact pt.1 (by simpa [z] using hq)
    have hx : ∃ q' : ℚ, (B i:ℚ)/x=q'^2 := by
      refine ⟨5/q,?_⟩
      rw [hq]
      cases i <;> change 125/(5*q^2)=(5/q)^2 <;> field_simp <;> ring
    obtain ⟨u,hu⟩ := hx
    obtain ⟨R,hR,e⟩ := lift_square (tors_preserves pt) hu
    exact ⟨R,hR,Or.inr e⟩

end BealLayers.PhiFive

namespace BealLayers.CubicSextic

/-- Finite height sets and a backward lift, up to translation, bound every
admissible forward orbit for a degree-two map. -/
theorem height_bound_of_descent {α : Type*} (f t : α → α) (S : α → Prop)
    (H : α → ℕ) (C D : ℕ)
    (finite : ∀ B : ℕ, {x : α | S x ∧ H x ≤ B}.Finite)
    (growth : ∀ x, S x → H x ^ 2 ≤ C * H (f x))
    (translate : ∀ x, S x → H (t x) ≤ D * H x)
    (preserve : ∀ x, S x → S (f x)) (invariant : ∀ x, S x → f (t x) = f x)
    (lift : ∀ x, S x → ∃ y, S y ∧ (f y = x ∨ f y = t x))
    {w : α} (hw : S w) : H w ≤ C := by
  classical
  let B := max (H w) (max C (C*D))
  let T := (finite B).toFinset
  let U := T.image f
  have memT {x} : x ∈ T ↔ S x ∧ H x ≤ B := Set.Finite.mem_toFinset _
  have incl : U ⊆ U.image f := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hs,hb⟩ := memT.mp hx
    obtain ⟨y,hy,he⟩ := lift x hs
    have hyy := growth y hy
    have yy : H y ^ 2 ≤ B^2 := by
      rcases he with he|he
      · rw [he] at hyy
        exact hyy.trans (by simpa [sq] using (Nat.mul_le_mul ((le_max_left C (C*D)).trans (le_max_right (H w) _)) hb))
      · rw [he] at hyy
        calc H y^2 ≤ C*(D*H x) := hyy.trans (Nat.mul_le_mul_left _ (translate x hs))
             _ = (C*D)*H x := (Nat.mul_assoc _ _ _).symm
             _ ≤ B*B := Nat.mul_le_mul ((le_max_right C (C*D)).trans (le_max_right (H w) _)) hb
             _ = B^2 := (sq B).symm
    have hyT : y ∈ T := memT.mpr ⟨hy,by nlinarith⟩
    refine Finset.mem_image.mpr ⟨f y,Finset.mem_image.mpr ⟨y,hyT,rfl⟩,?_⟩
    rcases he with he|he
    · rw [he]
    · rw [he,invariant x hs]
  have stable : U=U.image f := Finset.eq_of_subset_of_card_le incl Finset.card_image_le
  have fw : f w ∈ U := Finset.mem_image.mpr ⟨w,memT.mpr ⟨hw,le_max_left _ _⟩,rfl⟩
  obtain ⟨z,hz,top⟩ := Finset.exists_max_image U H ⟨_,fw⟩
  have fz : f z ∈ U := stable ▸ Finset.mem_image.mpr ⟨z,hz,rfl⟩
  obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hz
  have hzS : S z := ev ▸ preserve v (memT.mp hv).1
  have up := (growth z hzS).trans (Nat.mul_le_mul_left C (top _ fz))
  have cap : H z ≤ C := by
    by_contra! h
    nlinarith [Nat.mul_lt_mul_of_pos_right h (by omega : 0<H z)]
  have hww := (growth w hw).trans (Nat.mul_le_mul_left C ((top _ fw).trans cap))
  nlinarith

end BealLayers.CubicSextic

/-! A uniform height bound for the rational points on the two isogenous
curves. The choice of normalized 2-isogenies gives a bound of 3250. -/

namespace BealLayers.PhiFive

def pairH (a b : ℤ) := max a.natAbs b.natAbs
def H (x : ℚ) := max x.num.natAbs x.den
def numF (i : Bool) (a b : ℤ) := a^2+A i*a*b+B i*b^2
def denF (i : Bool) (a b : ℤ) := (h i)^2*a*b

private theorem cop_num_den (x : ℚ) : IsRelPrime x.num (x.den:ℤ) :=
  (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)).isRelPrime

private theorem reduced_scale {x : ℚ} {p q : ℤ} (q0 : q≠0) (hv : x=(p:ℚ)/q) :
    ∃ g : ℤ, g≠0 ∧ p=g*x.num ∧ q=g*(x.den:ℤ) := by
  have dx : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  have eq : p*(x.den:ℤ)=x.num*q := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast q0) (by exact_mod_cast x.den_ne_zero)).mp
      (hv.symm.trans x.num_div_den.symm)
  have bd : (x.den:ℤ)∣q := (cop_num_den x).symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  obtain ⟨g,hg⟩ := bd
  refine ⟨g,?_,?_,by simpa [mul_comm] using hg⟩
  · intro z; exact q0 (by simpa [z] using hg)
  · apply mul_right_cancel₀ dx
    rw [eq,hg]; ring

private theorem pair_scale (a b g : ℤ) : pairH (g*a) (g*b)=g.natAbs*pairH a b := by
  simp [pairH,Int.natAbs_mul,Nat.mul_max_mul_left]

theorem height_le_pair {x : ℚ} {p q : ℤ} (q0 : q≠0) (hx : x=(p:ℚ)/q) :
    H x ≤ pairH p q := by
  obtain ⟨g,g0,ep,eq⟩ := reduced_scale q0 hx
  rw [ep,eq,pair_scale]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr g0)

theorem height_of_reduced {x : ℚ} {p q : ℤ} (q0 : q≠0) (cop : IsRelPrime p q) (hv : x=(p:ℚ)/q) :
    H x=pairH p q := by
  obtain ⟨g,g0,ep,eq⟩ := reduced_scale q0 hv
  have gu : IsUnit g := cop (show g∣p from ⟨_,ep⟩) (show g∣q from ⟨_,eq⟩)
  rw [ep,eq,pair_scale,Int.isUnit_iff_natAbs_eq.mp gu,one_mul]; rfl

private theorem den_common {i : Bool} {p q d : ℤ} (co : IsRelPrime p q)
    (np : d∣numF i p q) (dp : d∣denF i p q) : d∣(h i)^2*B i := by
  have dv : d∣(h i)^2*(p*q) := by simpa [denF,mul_assoc] using dp
  obtain ⟨a,b,ah,bp,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  have bd : b∣d := eq ▸ dvd_mul_left _ _
  have bB := RationalTwoDescent.common_divisor co bp (bd.trans np)
  exact eq ▸ mul_dvd_mul ah bB

private theorem arch (i : Bool) (a b : ℤ) (ap : 0≤a) (bp : 0≤b) :
    (pairH a b)^2 ≤ (if i then 1 else 26)*pairH (numF i a b) (denF i a b) := by
  have f := le_max_left |numF i a b| |denF i a b|
  have g := le_max_right |numF i a b| |denF i a b|
  have fp := (le_abs_self (numF i a b)).trans f
  have gp := (le_abs_self (denF i a b)).trans g
  have hr : (max |a| |b|)^2 ≤ (if i then 1 else 26 : ℤ)*max |numF i a b| |denF i a b| := by
    generalize max |numF i a b| |denF i a b| = M at fp gp ⊢
    rw [abs_of_nonneg ap,abs_of_nonneg bp]
    rcases le_total a b with low|high
    · rw [max_eq_right low]
      cases i <;> norm_num [numF,denF,A,B,h] at fp gp ⊢ <;>
        nlinarith only [fp,gp,sq_nonneg a,sq_nonneg b,mul_nonneg ap bp]
    · rw [max_eq_left high]
      cases i <;> norm_num [numF,denF,A,B,h] at fp gp ⊢ <;>
        nlinarith only [fp,gp,sq_nonneg a,sq_nonneg b,mul_nonneg ap bp]
  apply Int.ofNat_le.mp
  cases i <;> simpa [pairH,Int.natCast_natAbs] using hr

private theorem growth (P : State) (pt : valid P) : H P.2 ^2 ≤ 3250*H (iso P).2 := by
  obtain ⟨i,x⟩ := P
  have xp := valid_positive pt
  let p := x.num
  let q : ℤ := x.den
  have pn : 0<p := Rat.num_pos.mpr xp
  have qn : 0<q := by dsimp [q]; exact_mod_cast x.den_pos
  have cop : IsRelPrime p q := cop_num_den x
  have nn : denF i p q≠0 := by
    dsimp [denF]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by cases i <;> decide : h i≠0)) pn.ne') qn.ne'
  have val : mapX i x=(numF i p q:ℚ)/(denF i p q:ℚ) := by
    have rep : x=(p:ℚ)/q := by exact_mod_cast x.num_div_den.symm
    conv_lhs => rw [rep]
    dsimp [mapX,numF,denF]
    push_cast
    have pnq : (p:ℚ)≠0 := by exact_mod_cast pn.ne'
    have qnq : (q:ℚ)≠0 := by exact_mod_cast qn.ne'
    have hnq : (h i:ℚ)≠0 := by cases i <;> norm_num [h]
    field_simp [pnq,qnq,hnq]
  obtain ⟨g,g0,eg,eh⟩ := reduced_scale nn val
  have gd := den_common cop (show g∣numF i p q from ⟨_,eg⟩) (show g∣denF i p q from ⟨_,eh⟩)
  have gcap : g.natAbs ≤ ((h i)^2*B i).natAbs := Nat.le_of_dvd
    (by cases i <;> decide) (Int.natAbs_dvd_natAbs.mpr gd)
  have raw : pairH (numF i p q) (denF i p q)=g.natAbs*H (mapX i x) := by
    rw [eg,eh,pair_scale]; rfl
  have bound := arch i p q pn.le qn.le
  rw [raw] at bound
  change (pairH p q)^2 ≤ 3250*H (mapX i x)
  calc _ ≤ (if i then 1 else 26)*(g.natAbs*H (mapX i x)) := bound
       _ = ((if i then 1 else 26)*g.natAbs)*H (mapX i x) := (Nat.mul_assoc ..).symm
       _ ≤ _ := Nat.mul_le_mul_right _ (by cases i <;> norm_num [h,B] at gcap ⊢ <;> omega)

private theorem translate_bound (P : State) (pt : valid P) : H (tors P).2 ≤ 125*H P.2 := by
  obtain ⟨i,x⟩ := P
  have pn : x.num≠0 := (Rat.num_pos.mpr (valid_positive pt)).ne'
  have val : (B i:ℚ)/x=(((B i)*(x.den:ℤ):ℤ):ℚ)/x.num := by
    conv_lhs => rw [← x.num_div_den]
    push_cast; field_simp
  refine (height_le_pair pn val).trans ?_
  dsimp [pairH,H]
  rw [Int.natAbs_mul]
  have bc : (B i).natAbs≤125 := by cases i <;> decide
  apply max_le
  · exact Nat.mul_le_mul bc (le_max_right ..)
  · exact (le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by decide : 0<125))

private theorem finite_height (n : ℕ) : {P : State | valid P ∧ H P.2≤n}.Finite := by
  let den : Set ℕ := Set.Icc 0 n
  let num : Set ℤ := Set.Icc (-(n:ℤ)) n
  have dn : den.Finite := Set.finite_Icc _ _
  have nn : num.Finite := Set.finite_Icc _ _
  apply (((Set.finite_univ (α:=Bool)).prod (nn.prod dn)).image
    (fun p : Bool × (ℤ × ℕ) => (p.1,(p.2.1:ℚ)/p.2.2))).subset
  rintro ⟨i,x⟩ ⟨_,hx⟩
  change max x.num.natAbs x.den≤n at hx
  obtain ⟨le,de⟩ := max_le_iff.mp hx
  exact ⟨(i,x.num,x.den),⟨Set.mem_univ _,⟨by change -(n:ℤ)≤x.num ∧ x.num≤n; omega,
    (show x.den∈den from ⟨Nat.zero_le _,de⟩)⟩⟩,by simp [x.num_div_den]⟩

theorem uniform_height {P : State} (pt : valid P) : H P.2≤3250 :=
  CubicSextic.height_bound_of_descent iso tors valid (fun p => H p.2) 3250 125
    finite_height growth translate_bound iso_preserves iso_tors iso_lift pt

end BealLayers.PhiFive

namespace BealLayers.PhiFive

private def F (a b : ℕ) := a^4+50*a^2*b^2+125*b^4

private theorem bounded_quartic : ∀ a b : Fin 58, 0<b.val →
    (F a.val b.val).sqrt^2≠F a.val b.val := by
  decide +kernel

/-- Poonen's elliptic quartic with its point at infinity removed. -/
theorem cyclotomic_affine_quartic_empty (q v : ℚ) :
    v^2≠q^4+50*q^2+125 := by
  intro eq
  by_cases q0 : q=0
  · rw [q0] at eq
    norm_num at eq
    have sq : IsSquare (125:ℚ) := ⟨v,by rw [←pow_two,eq]⟩
    exact (by norm_num : ¬IsSquare (125:ℕ)) (Rat.isSquare_natCast_iff.mp sq)
  have valid' : valid (true,q^2) := by
    refine ⟨pow_ne_zero 2 q0,q*v,?_⟩
    change (q*v)^2=q^2*((q^2)^2+(50:ℚ)*q^2+125)
    rw [mul_pow,eq]; ring
  have height := uniform_height valid'
  change max (q^2).num.natAbs (q^2).den≤3250 at height
  rw [Rat.num_pow,Rat.den_pow,Int.natAbs_pow] at height
  obtain ⟨ncap,dcap⟩ := max_le_iff.mp height
  have cap (u : ℕ) (h : u^2≤3250) : u<58 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  let n := q.num.natAbs
  let d := q.den
  have nd : (d:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have a2 : (n:ℚ)^2=(q.num:ℚ)^2 := by
    exact_mod_cast (show (q.num.natAbs:ℤ)^2=q.num^2 by rw [Int.natCast_natAbs,sq_abs])
  have a4 : (n:ℚ)^4=(q.num:ℚ)^4 := by linear_combination ((n:ℚ)^2+(q.num:ℚ)^2)*a2
  have base : q=(q.num:ℚ)/d := q.num_div_den.symm
  rw [base] at eq
  field_simp [nd] at eq
  have sq : IsSquare ((F n d:ℕ):ℚ) := by
    refine ⟨v*d^2,?_⟩
    unfold F
    push_cast
    rw [a2,a4]
    linear_combination -eq
  obtain ⟨w,hw⟩ := Rat.isSquare_natCast_iff.mp sq
  have hs : (F n d).sqrt^2=F n d := by rw [hw,Nat.sqrt_eq,pow_two]
  exact bounded_quartic ⟨n,cap n ncap⟩ ⟨d,cap d dcap⟩ q.den_pos hs

/-- A rational point on the homogeneous twisted fifth cyclotomic form
lies on the diagonal. See Bjorn Poonen, Acta Arithmetica 86 (1998),
p. 195, equation (5), after changing the sign of one input. -/
theorem fifth_cyclotomic_five_square {x y z : ℚ}
    (eq : x^4+x^3*y+x^2*y^2+x*y^3+y^4=5*z^2) : x=y := by
  by_contra h
  apply cyclotomic_affine_quartic_empty (5*(x+y)/(x-y)) (100*z/(x-y)^2)
  field_simp [sub_ne_zero.mpr h]
  linear_combination -2000*eq

end BealLayers.PhiFive

namespace BealLayers.QuinticContact

/-- The fifth cyclotomic cofactor at a difference of two signed fifth powers.
After dividing out 5, the cofactor is coprime to the difference, hence a square. -/
theorem fifth_difference_square_cofactor {X Y W : ℤ} (cop : IsCoprime X Y)
    (eqn : X^5-Y^5=5*W^2) :
    ∃ z : ℤ, X^4+X^3*Y+X^2*Y^2+X*Y^3+Y^4=5*z^2 := by
  have zz := congrArg (fun n : ℤ => (n:ZMod 5)) eqn
  push_cast at zz
  have dv : (5:ℤ)∣X-Y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact (by decide : ∀ x y w : ZMod 5, x^5-y^5=5*w^2 → x-y=0) _ _ _ zz
  obtain ⟨k,hk⟩ := dv
  have hx : X=Y+5*k := by linarith
  let F := X^4+X^3*Y+X^2*Y^2+X*Y^3+Y^4
  let L := 2*Y^3+10*k*Y^2+25*k^2*Y+25*k^3
  let R := Y^4+(X-Y)*L
  have factor : F=5*R := by dsimp [F,R,L]; rw [hx]; ring
  have prod : (X-Y)*R=W^2 := by
    have e : (X-Y)*F=X^5-Y^5 := by dsimp [F]; ring
    rw [factor,eqn] at e
    nlinarith only [e]
  have cr : IsCoprime (X-Y) R := by
    obtain ⟨a,b,ab⟩ := cop
    have c : IsCoprime (X-Y) Y := ⟨a,a+b,by linear_combination ab⟩
    exact (c.pow_right (n:=4)).add_mul_left_right _
  obtain ⟨z,hz⟩ := Int.sq_of_isCoprime cr.symm (by rw [mul_comm]; exact prod)
  have fp : 0≤F := by
    dsimp [F]
    nlinarith only [sq_nonneg (2*X^2+X*Y),sq_nonneg (X*Y+2*Y^2),sq_nonneg (X*Y)]
  refine ⟨z,?_⟩
  change F=5*z^2
  rcases hz with e|e
  · rw [factor,e]
  · nlinarith [sq_nonneg z]

end BealLayers.QuinticContact

namespace BealLayers.PhiFive

/-- A five-times-square gap between signed coprime fifth powers is zero. -/
theorem five_times_square_gap {x y w : ℤ} (cop : IsCoprime x y) (eqn : x^5-y^5=5*w^2) : x=y := by
  obtain ⟨z,hz⟩ := QuinticContact.fifth_difference_square_cofactor cop eqn
  exact_mod_cast (fifth_cyclotomic_five_square (x:=(x:ℚ)) (y:=(y:ℚ)) (z:=(z:ℚ)) (by exact_mod_cast hz))

/-- The ramified square-output chamber of a signed fifth-power difference. -/
theorem ramified_fifth_difference_square {X Y W : ℤ} (cop : IsCoprime X Y)
    (ram : (5:ℤ)∣X-Y) (eqn : X^5-Y^5=W^2) : X=Y := by
  obtain ⟨k,hk⟩ := ram
  have hx : X=Y+5*k := by linarith
  let F := X^4+X^3*Y+X^2*Y^2+X*Y^3+Y^4
  let L := 2*Y^3+10*k*Y^2+25*k^2*Y+25*k^3
  let R := Y^4+(X-Y)*L
  have factor : F=5*R := by dsimp [F,R,L]; rw [hx]; ring
  have prod : (5*(X-Y))*R=W^2 := by
    have e : (X-Y)*F=X^5-Y^5 := by dsimp [F]; ring
    rw [factor,eqn] at e
    linear_combination e
  have c : IsCoprime (X-Y) Y := by
    obtain ⟨a,b,ab⟩ := cop
    exact ⟨a,a+b,by linear_combination ab⟩
  have cr : IsCoprime (X-Y) R := (c.pow_right (n:=4)).add_mul_left_right _
  have c5 : IsCoprime (5:ℤ) R := cr.of_isCoprime_of_dvd_left ⟨k,hk⟩
  obtain ⟨z,hz⟩ := Int.sq_of_isCoprime (c5.mul_left cr).symm ((mul_comm ..).trans prod)
  have fp : 0≤F := by
    dsimp [F]
    nlinarith only [sq_nonneg (2*X^2+X*Y),sq_nonneg (X*Y+2*Y^2),sq_nonneg (X*Y)]
  have ee : F=5*z^2 := by rcases hz with e|e <;> nlinarith only [factor,e,fp,sq_nonneg z]
  exact_mod_cast (fifth_cyclotomic_five_square (x:=(X:ℚ)) (y:=(Y:ℚ)) (z:=(z:ℚ)) (by exact_mod_cast ee))

theorem ramified_fifth_pair_even_output {x y z : ℤ} {r : ℕ} (cp : IsCoprime x y)
    (ram : (5:ℤ)∣x+y) (even : Even r) (nz : z≠0) : x^5+y^5≠z^r := by
  intro eq
  obtain ⟨k,hk⟩ := even
  have co : IsCoprime x (-y) := by
    obtain ⟨a,b,e⟩ := cp
    exact ⟨a,-b,by linear_combination e⟩
  have h : x= -y := ramified_fifth_difference_square (W:=z^k) co
    (by simpa using ram) (by rw [hk,pow_add] at eq; linear_combination eq)
  rw [h] at eq
  have z0 : z^r=0 := by linear_combination -eq
  exact (pow_ne_zero r nz) z0

end BealLayers.PhiFive

namespace BealLayers.Golden.SquareTransfer
open BetaHeight

private def cycl (x y:ℤ) := x^4-x^3*y+x^2*y^2-x*y^3+y^4
private def gFactor (x y:ℤ) : G := ⟨x^2+y^2,-x*y⟩

private theorem data_cycl {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^2) :
    ∃ a b:ℤ, x+y=a^2 ∧ cycl x y=b^2 ∧ IsCoprime (5*(x*y)^2) (cycl x y) := by
  have un : ¬(5:ℤ)∣x+y := fun h => PhiFive.ramified_fifth_pair_even_output cp h (by decide : Even 2) nz eq
  have cf : IsCoprime (5:ℤ) (x+y) := Int.isCoprime_iff_nat_coprime.mpr (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => un (Int.natAbs_dvd_natAbs.mp h)))
  have ly : IsCoprime (x+y) y := by obtain ⟨a,b,ab⟩ := cp; exact ⟨a,b-a,by linear_combination ab⟩
  have cxy : IsCoprime (x+y) (cycl x y) := by
    obtain ⟨a,b,ab⟩ := cf.symm.mul_right (ly.pow_right (n:=4))
    exact ⟨a-b*(x^3-2*x^2*y+3*x*y^2-4*y^3),b,by dsimp [cycl];linear_combination ab⟩
  have fc : IsCoprime (5:ℤ) (cycl x y) := by
    obtain ⟨a,b,ab⟩ := cf.pow_right (n:=4)
    exact ⟨a+b*x*y*(x^2+x*y+y^2),b,by dsimp [cycl];linear_combination ab⟩
  have cx (A B:ℤ) (c:IsCoprime A B) : IsCoprime A (cycl A B) := by
    obtain ⟨a,b,ab⟩ := c.pow_right (n:=4)
    exact ⟨a-b*(A^3-A^2*B+A*B^2-B^3),b,by dsimp [cycl];linear_combination ab⟩
  have cy : IsCoprime y (cycl x y) := by convert cx y x cp.symm using 1; dsimp [cycl];ring
  have cs := fc.mul_left (((cx x y cp).mul_left cy).pow_left (m:=2))
  have fac : (x+y)*cycl x y=z^2 := by dsimp [cycl]; linear_combination eq
  have fn : (x+y).natAbs*(cycl x y).natAbs=z.natAbs^2 := by simpa only [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs fac
  have natco := Int.isCoprime_iff_nat_coprime.mp cxy
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr natco.gcd_eq_one) fn
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr natco.symm.gcd_eq_one) ((mul_comm ..).trans fn)
  have fp : 0≤cycl x y := by dsimp [cycl];nlinarith only [sq_nonneg (2*x^2-x*y),sq_nonneg (x*y-2*y^2),sq_nonneg (x*y)]
  have lp : 0≤x+y := by
    by_contra! n
    have p := mul_nonpos_of_nonpos_of_nonneg n.le fp
    rw [fac] at p
    exact (sq_pos_of_ne_zero nz).not_ge (by linear_combination p)
  refine ⟨a,b,?_,?_,cs⟩
  · simpa only [Int.natCast_natAbs,abs_of_nonneg lp,Nat.cast_pow] using congrArg (fun v:ℕ => (v:ℤ)) ha
  · simpa only [Int.natCast_natAbs,abs_of_nonneg fp,Nat.cast_pow] using congrArg (fun v:ℕ => (v:ℤ)) hb

private theorem raw_golden_square {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^2) :
    ∃ (a b:ℤ) (w:G), x+y=a^2 ∧ cycl x y=b^2 ∧ gFactor x y=w^2 := by
  obtain ⟨a,b,lin,norm,cop⟩ := data_cycl cp nz eq
  let α := gFactor x y
  have nr : α.norm=cycl x y := by rw [golden_norm];dsimp [α,gFactor,cycl];ring
  have gc : IsRelPrime α (star α) := by
    intro d da db
    have dd := dvd_pow (dvd_sub da db) (by decide : (2:ℕ)≠0)
    have df : d∣((cycl x y:ℤ):G) := by
      have h := dvd_mul_of_dvd_left da (star α)
      rwa [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,nr,algebraMap_int_eq] at h
    have dif : (α-star α)^2=((5*(x*y)^2:ℤ):G) := by
      ext <;> simp [α,gFactor,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
        show (5:G).re=5 by rfl,show (5:G).im=0 by rfl] <;> ring
    rw [dif] at dd
    exact (cop.map (Int.castRingHom G)).isRelPrime dd df
  have pos (s:Bool) : 0<valG s α := by
    have upper : rootV true≤2 := by dsimp [rootV]; have := Real.sq_sqrt (by norm_num : (0:ℝ)≤5); nlinarith
    have bound : (rootV s)^2<4 := by rw [root_sq];cases s <;> linarith [root_sizes.2.1]
    have ne : x≠0 ∨ y≠0 := by by_contra! bad; rw [bad.1,bad.2] at eq; exact (pow_ne_zero 2 nz) (by simpa using eq.symm)
    have hh : 0<(x:ℝ)^2+(y:ℝ)^2 := by
      rcases ne with h|h
      · nlinarith [sq_pos_of_ne_zero (show (x:ℝ)≠0 by exact_mod_cast h),sq_nonneg (y:ℝ)]
      · nlinarith [sq_pos_of_ne_zero (show (y:ℝ)≠0 by exact_mod_cast h),sq_nonneg (x:ℝ)]
    have sp := mul_pos (sub_pos.mpr bound) hh
    dsimp [α,gFactor,valG,valK,embed]
    push_cast
    nlinarith only [sp,sq_nonneg (2*(x:ℝ)-rootV s*y),sq_nonneg (2*(y:ℝ)-rootV s*x)]
  have fac : α*star α=(b:G)^2 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,nr,norm,map_pow,algebraMap_int_eq]
    rfl
  let := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨v,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr gc) fac
  have upos (s:Bool) : 0<valG s (u:G) := by
    have p := pos s
    rw [←hu,map_mul,map_pow] at p
    exact pos_of_mul_pos_right p (by positivity)
  obtain ⟨r,hr⟩ := golden_positive_unit_square u.isUnit (upos true) (upos false)
  refine ⟨a,b,v*r,lin,norm,?_⟩
  change α=(v*r)^2
  rw [←hu,hr];ring

private theorem residues_square {x y a b:ℤ} (cp:IsCoprime x y)
    (h:x+y=a^2) (f:cycl x y=b^2) :
    (x%4=1 ∧ y%4=0) ∨ (y%4=1 ∧ x%4=0) := by
  have pp : ¬(4*(x:ZMod 8)=0 ∧ 4*(y:ZMod 8)=0) := by
    have even (u:ℤ) (h:4*(u:ZMod 8)=0) : (2:ℤ)∣u := by
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*u) 8).mp (by push_cast;exact h)
      exact ⟨k,by norm_num at hk;omega⟩
    exact fun p => (show ¬IsUnit (2:ℤ) by decide) (cp.isRelPrime (even x p.1) (even y p.2))
  have e1:=congrArg (fun n:ℤ => (n:ZMod 8)) h
  have e2:=congrArg (fun n:ℤ => (n:ZMod 8)) f
  dsimp [cycl] at e2
  push_cast at e1 e2
  have cert : ∀ x y a b:ZMod 8, ¬(4*x=0 ∧ 4*y=0) → x+y=a^2 →
      x^4-x^3*y+x^2*y^2-x*y^3+y^4=b^2 → (2*x=2 ∧ 2*y=0) ∨ (2*y=2 ∧ 2*x=0) := by decide +kernel
  have rem (u v:ℤ) (h:2*(u:ZMod 8)=2*(v:ZMod 8)) : u%4=v%4 := by
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*(u-v)) 8).mp (by push_cast;linear_combination h)
    norm_num at hk
    omega
  rcases cert x y a b pp e1 e2 with ⟨a,b⟩|⟨a,b⟩
  · left;exact ⟨rem x 1 (by simpa using a),rem y 0 (by simpa using b)⟩
  · right;exact ⟨rem y 1 (by simpa using a),rem x 0 (by simpa using b)⟩

theorem signed_fifths_square_golden {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^2) :
    ∃ t:G, (⟨x^2+y^2-x*y,x*y⟩:G)=t^2 ∧ (2:G)∣t-1 ∧
      ((x%4=1 ∧ y%4=0) ∨ (y%4=1 ∧ x%4=0)) := by
  obtain ⟨a,b,w,hh,ff,hw⟩ := raw_golden_square cp nz eq
  have res := residues_square cp hh ff
  let t:=star w
  have h : (⟨x^2+y^2-x*y,x*y⟩:G)=t^2 := by
    dsimp [t]; rw [←star_pow,←hw];ext <;> (simp [gFactor]; try ring)
  refine ⟨t,h,?_,res⟩
  have oddreal : ((x:ZMod 2)=1 ∧ (y:ZMod 2)=0) ∨ ((y:ZMod 2)=1 ∧ (x:ZMod 2)=0) := by
    have cv (u v:ℤ) (h:u%4=v%4) : (u:ZMod 2)=(v:ZMod 2) := by
      apply sub_eq_zero.mp
      have du : (2:ℤ)∣u-v := by omega
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (u-v) 2).mpr du
    rcases res with ⟨a,b⟩|⟨a,b⟩
    · left;exact ⟨by simpa using cv x 1 a,by simpa using cv y 0 b⟩
    · right;exact ⟨by simpa using cv y 1 a,by simpa using cv x 0 b⟩
  have re:=congrArg QuadraticAlgebra.re h
  have im:=congrArg QuadraticAlgebra.im h
  simp only [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,one_mul] at re im
  have m:=congrArg (fun z:ℤ=>(z:ZMod 2)) re
  have n:=congrArg (fun z:ℤ=>(z:ZMod 2)) im
  push_cast at m n
  have cert : ∀ a b:ZMod 2, 1=a*a+b*b → 0=a*b+b*a+b*b → a=1 ∧ b=0 := by decide
  have both : (t.re:ZMod 2)=1 ∧ (t.im:ZMod 2)=0 := by
    rcases oddreal with ⟨xx,yy⟩|⟨yy,xx⟩
    all_goals apply cert _ _ <;> first | simpa [xx,yy] using m | simpa [xx,yy] using n
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t.re-1) 2).mp (by push_cast;rw [both.1,sub_self])
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t.im 2).mp both.2
  refine ⟨⟨j,k⟩,?_⟩
  ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    show (2:G).re=2 by rfl,show (2:G).im=0 by rfl,show (1:G).re=1 by rfl,show (1:G).im=0 by rfl] <;> omega

end BealLayers.Golden.SquareTransfer

namespace BealLayers.Golden.SquareTransfer

private abbrev H4 := QuadraticAlgebra (ZMod 4) 1 1
private abbrev ph : H4 := ⟨0,1⟩
private def red : G →+* H4 where
  toFun u := ⟨u.re,u.im⟩
  map_zero' := by ext <;> rfl
  map_one' := by ext <;> rfl
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

private theorem nonsquare_mod_four {e:H4} (cl:e= -1 ∨ e=ph ∨ e= -ph) (U V:H4)
    (re:1=e*(U^2-V^2)) (im:0=e*(2*U*V+(ph-1)*V^2)) : False := by
  obtain ⟨a,b⟩ := U
  obtain ⟨c,d⟩ := V
  have check (g:H4) (h:∀ a b c d:ZMod 4, let U:H4:=⟨a,b⟩
                                           let V:H4:=⟨c,d⟩
                                           1=g*(U^2-V^2) → 0=g*(2*U*V+(ph-1)*V^2) → False)
      (eg:e=g) : False := by subst g; exact h a b c d re im
  rcases cl with h|h|h
  · exact check (-1) (by decide +kernel) h
  · exact check ph (by decide +kernel) h
  · exact check (-ph) (by decide +kernel) h

/-- Modulo four, a cyclotomic integer square multiplied by a real unit
can agree with a scalar one only in the square unit class. -/
theorem unit_residue_square {e U V:G} {x y:ℤ} (he:IsUnit e)
    (xm:x%4=1) (ym:y%4=0) (re:(x:G)=e*(U^2-V^2)) (im:(y:G)=e*(2*U*V+(phiG-1)*V^2)) :
    ∃r:G,e=r^2 := by
  have xcast : (x:H4)=1 := by
    have xx : x=1+4*(x/4) := by omega
    rw [xx];push_cast;rw [show (4:H4)=0 by decide];ring
  have ycast : (y:H4)=0 := by
    have yy : y=4*(y/4) := by omega
    rw [yy];push_cast;rw [show (4:H4)=0 by decide];ring
  have impossible (g r:G) (gc:red g= -1 ∨ red g=ph ∨ red g= -ph) (h:e=g*r^2) : False := by
    have R : (x:G)=g*((r*U)^2-(r*V)^2) := by rw [re,h];ring
    have I : (y:G)=g*(2*(r*U)*(r*V)+(phiG-1)*(r*V)^2) := by rw [im,h];ring
    let A:=red r*red U
    let B:=red r*red V
    have s:=congrArg red R
    have t:=congrArg red I
    simp only [map_intCast,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,
      show red phiG=ph from rfl,xcast,ycast] at s t
    exact nonsquare_mod_four gc A B s t
  obtain ⟨r,h|h|h|h⟩ := golden_unit_class he
  · exact ⟨r,h⟩
  · exact (impossible (-1) r (Or.inl (by rw [map_neg,map_one])) (by rw [h];ring)).elim
  · exact (impossible phiG r (Or.inr (Or.inl rfl)) h).elim
  · exact (impossible (-phiG) r (Or.inr (Or.inr (by rw [map_neg];rfl))) h).elim

end BealLayers.Golden.SquareTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden BealLayers.Golden.FourthTransfer BealLayers.Golden.SquareTransfer

private theorem integral_cyclotomic_square {x y:ℤ} {t:G} (cp:IsCoprime x y)
    (five:¬(5:ℤ)∣x+y) (yn:y≠0) (xm:x%4=1) (ym:y%4=0)
    (mark:(⟨x^2+y^2-x*y,x*y⟩:G)=t^2) (t2:(2:G)∣t-1) :
    ∃ U V:G, (x:G)=U^2-V^2 ∧ (y:G)=2*U*V+(phiG-1)*V^2 := by
  obtain ⟨e,U,V,re,im⟩ := golden_square_associated_vectors cp five yn xm ym mark t2
  obtain ⟨r,er⟩ := unit_residue_square e.isUnit xm ym re im
  rw [er] at re im
  exact ⟨r*U,r*V,by linear_combination re,by linear_combination im⟩

private theorem integral_to_field {x y:ℤ} {U V:G} (re:(x:G)=U^2-V^2)
    (im:(y:G)=2*U*V+(phiG-1)*V^2) : IsSquare (scalar x+zz*scalar y) := by
  refine ⟨(⟨embed U,embed V⟩:L),?_⟩
  have e1 := congrArg embed re
  have e2 := congrArg embed im
  simp only [map_intCast,map_mul,map_pow,map_add,map_sub,map_one,map_ofNat,embed_phi] at e1 e2
  have embInt (n:ℤ) : (⟨(n:ℚ),0⟩:K)=(n:K) := by ext <;> simp
  apply QuadraticAlgebra.ext
  · simp [scalar,zz,embInt,QuadraticAlgebra.re_mul]
    linear_combination e1
  · simp [scalar,zz,embInt,QuadraticAlgebra.im_mul]
    linear_combination e2

private theorem swap_square_root {x y:ℤ} (h:IsSquare (scalar y+zz*scalar x)) :
    IsSquare (scalar x+zz*scalar y) := by
  have sz : star zz*zz=1 := by decide +kernel
  have ss (n:ℤ) : star (scalar n)=scalar n := by ext <;> simp [scalar]
  have zs : zz*star (scalar y+zz*scalar x)=scalar x+zz*scalar y := by
    rw [star_add,star_mul',ss,ss]; linear_combination (scalar x)*sz
  obtain ⟨u,hu⟩ := h
  refine ⟨zz^3*star u,?_⟩
  rw [←zs,hu,star_mul']
  calc zz*(star u*star u)=zz^5*zz*(star u*star u) := by rw [show zz^5=1 by decide +kernel,one_mul]
       _ = _ := by ring

/-- Every primitive nontrivial signed solution of x⁵+y⁵=z² gives a square
in the full fifth cyclotomic field, in either parity orientation. -/
theorem signed_fifths_square_cyclotomic_square {x y z:ℤ} (cp:IsCoprime x y)
    (xn:x≠0) (yn:y≠0) (zn:z≠0) (eq:x^5+y^5=z^2) : IsSquare (scalar x+zz*scalar y) := by
  obtain ⟨t,mark,tm,r⟩ := signed_fifths_square_golden cp zn eq
  have five : ¬(5:ℤ)∣x+y := fun h => BealLayers.PhiFive.ramified_fifth_pair_even_output cp h (by decide : Even 2) zn eq
  rcases r with ⟨rx,ry⟩|⟨ry,rx⟩
  · obtain ⟨u,v,re,im⟩ := integral_cyclotomic_square cp five yn rx ry mark tm
    exact integral_to_field re im
  · have m :(⟨y^2+x^2-y*x,y*x⟩:G)=t^2 := by simpa only [add_comm (y^2) (x^2),mul_comm y x] using mark
    obtain ⟨u,v,re,im⟩ := integral_cyclotomic_square cp.symm (by simpa [add_comm] using five) xn ry rx m tm
    exact swap_square_root (integral_to_field re im)

/-- The same cyclotomic square is forced for every even exponent on the
right-hand side. -/
theorem signed_fifths_even_cyclotomic_square {x y z:ℤ} {n:ℕ} (cp:IsCoprime x y)
    (xn:x≠0) (yn:y≠0) (zn:z≠0) (en:Even n) (eq:x^5+y^5=z^n) : IsSquare (scalar x+zz*scalar y) := by
  obtain ⟨k,hk⟩ := en
  exact signed_fifths_square_cyclotomic_square cp xn yn (pow_ne_zero k zn)
    (by rw [hk,pow_add] at eq; simpa only [sq] using eq)

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

theorem scalar_int (x:ℤ) : scalar x=(x:L) := by
  apply QuadraticAlgebra.ext
  · apply QuadraticAlgebra.ext <;> simp [scalar,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]
  · simp [scalar,QuadraticAlgebra.im_intCast]

theorem square_cover {x y z:ℤ} (xn:x≠0) (yn:y≠0) (zn:z≠0) (cp:IsCoprime x y)
    (eq:x^5+y^5=z^2) :
    (∃s:L,s^2=(x:L)+zz*(y:L)) ∨ (∃s:L,s^2=(y:L)+zz*(x:L)) := by
  obtain ⟨s,h⟩ := signed_fifths_square_cyclotomic_square cp xn yn zn eq
  exact Or.inl ⟨s,by simpa only [scalar_int,sq] using h.symm⟩

end BealLayers.QuinticTransfer

namespace BealLayers.Golden

theorem integral_root {z : K} {n : G} (h : z^2=embed n) : ∃ t : G, embed t=z := by
  obtain ⟨a,b,b0,hco,rfl⟩ := reduced_rep z
  have nz : embed b≠0 := mt embed_zero_iff.mp b0
  have e : a^2=n*b^2 := by
    apply embed_injective
    simp only [map_pow,map_mul]
    field_simp [nz] at h
    simpa [mul_comm] using h
  have bd : b ∣ a^2 := ⟨n*b, by rw [e]; ring⟩
  obtain ⟨u,eu⟩ := hco.symm.pow_right.isUnit_of_dvd bd
  subst b
  refine ⟨a*↑u⁻¹,(eq_div_iff nz).mpr ?_⟩
  rw [← map_mul]
  simp [mul_assoc]

private theorem common_divisor {A B p q d : G} (co : IsRelPrime p q)
    (h1 : d∣p*q) (h2 : d∣p^2+A*p*q+B*q^2) : d∣B := by
  have dq : IsRelPrime d q := by
    intro t td tq
    have tf := td.trans h2
    have t1 : t∣A*p*q := tq.trans (dvd_mul_left q _)
    have t2 : t∣B*q^2 := tq.trans ⟨B*q,by ring⟩
    have tp : t∣p^2 := by
      convert dvd_sub (dvd_sub tf t2) t1 using 1 <;> ring
    exact co.symm.pow_right tq tp
  have dp := dq.dvd_of_dvd_mul_right h1
  have t1 : d∣p^2 := dp.trans ⟨p,by ring⟩
  have t2 : d∣A*p*q := dp.trans ⟨A*q,by ring⟩
  have db : d∣B*q^2 := by
    convert dvd_sub (dvd_sub h2 t1) t2 using 1 <;> ring
  exact dq.pow_right.dvd_of_dvd_mul_right db

theorem divisor_square_class {A B:G} (B_ne:B≠0) {x y : K} (x0 : x≠0)
    (h : y^2=x*(x^2+embed A*x+embed B)) :
    ∃ d : G, d∣B ∧ ∃ r : K, x=embed d*r^2 := by
  obtain ⟨p,q,q0,co,rfl⟩ := reduced_rep x
  have qn : embed q≠0 := mt embed_zero_iff.mp q0
  have p0 : p≠0 := by rintro rfl; simp at x0
  let F := p^2+A*p*q+B*q^2
  have eq : (y*embed q^2)^2=embed ((p*q)*F) := by
    simp only [F,map_mul,map_pow,map_add]
    field_simp [qn] at h
    linear_combination (embed q)*h
  obtain ⟨l,s,d,lc,hl,hs⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors (p*q) (mul_ne_zero p0 q0) F
  have db := common_divisor co (show d∣p*q from ⟨l,hl.symm⟩) ⟨s,hs.symm⟩
  have d0 : d≠0 := by intro h; exact B_ne (zero_dvd_iff.mp (h ▸ db))
  have dn : embed d≠0 := mt embed_zero_iff.mp d0
  obtain ⟨z,hz⟩ := integral_root (z:=y*embed q^2/embed d) (n:=l*s) (by
    rw [div_pow,eq,div_eq_iff (pow_ne_zero _ dn),← map_pow,← map_mul]
    apply congrArg embed
    rw [←hl,←hs]; ring)
  have zsq : l*s=z^2 := by
    apply embed_injective
    rw [map_pow,hz,div_pow,eq,eq_div_iff (pow_ne_zero _ dn),← map_pow,←map_mul]
    apply congrArg embed
    rw [←hl,←hs]; ring
  letI := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨a,u,eu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr lc) zsq
  refine ⟨d*(u:G),?_,embed a/embed q,?_⟩
  · exact (u.isUnit.mul_right_dvd.mpr db)
  · field_simp [qn]
    have ee := congrArg embed hl
    rw [←eu] at ee
    simp only [map_mul,map_pow] at *
    linear_combination -ee

end BealLayers.Golden

namespace BealLayers.Golden
open BetaHeight
namespace Legendre

def cls (c x:K) := ∃ r:K,x=c*r^2

private theorem four_classes {A B:G} {x y:K} (bu:IsUnit B) (x0:x≠0)
    (pt:y^2=x*(x^2+embed A*x+embed B)) :
    cls 1 x ∨ cls (-1) x ∨ cls phiK x ∨ cls (-phiK) x := by
  obtain ⟨d,dd,r,hr⟩ := divisor_square_class bu.ne_zero x0 pt
  obtain ⟨w,h|h|h|h⟩ := golden_unit_class (isUnit_of_dvd_unit dd bu)
  all_goals rw [hr,h];simp only [map_pow,map_mul,map_neg,embed_phi]
  · exact Or.inl ⟨embed w*r,by ring⟩
  · exact Or.inr (Or.inl ⟨embed w*r,by ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨embed w*r,by ring⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨embed w*r,by ring⟩))

private theorem sig {c x:K} (s:Bool) (h:cls c x) (nx:x≠0) :
    (0<valK s c ↔ 0<valK s x) := by
  obtain ⟨v,hv⟩ := h
  have nv : v≠0 := by intro e;apply nx;simp [hv,e]
  have pos := sq_pos_of_ne_zero ((map_ne_zero (valK s)).mpr nv)
  rw [hv,map_mul,map_pow]
  exact (mul_pos_iff_of_pos_right pos).symm

theorem legendre_classes {x y:K} (pt:y^2=x*(x-1)*(x+phiK)) (nx:x≠0) (n1:x-1≠0) :
    (cls 1 x ∧ cls 1 (x-1)) ∨ (cls 1 x ∧ cls phiK (x-1)) ∨
    (cls (-phiK) x ∧ cls (-1) (x-1)) ∨ (cls (-phiK) x ∧ cls (-phiK) (x-1)) := by
  have unit : IsUnit phiG := isUnit_iff_exists_inv.mpr ⟨iphiG,phi_inverse⟩
  have c1 := four_classes (A:=phiG-1) (B:= -phiG) unit.neg nx (y:=y) (by
    simp only [map_sub,map_one,map_neg,embed_phi]; linear_combination pt)
  have c2 := four_classes (A:=phiG+2) (B:=phiG+1) (by rw [←phiG_square];exact unit.pow _) n1 (y:=y) (by
    simp only [map_add,map_one,map_ofNat,embed_phi];linear_combination pt)
  have ef := congrArg (valK false) pt
  have et := congrArg (valK true) pt
  simp only [map_pow,map_mul,map_sub,map_one,map_add,val_phi] at ef et
  have xf : 0<valK false x := by
    by_contra! bad
    have neg : valK false x<0 := lt_of_le_of_ne bad ((map_ne_zero _).mpr nx)
    have e1 := mul_pos_of_neg_of_neg neg (show valK false x-1<0 by linarith)
    have e2 := mul_neg_of_pos_of_neg e1 (show valK false x+rootV false<0 by linarith [root_sizes.2.1])
    nlinarith only [e2,ef,sq_nonneg (valK false y)]
  have sx : cls 1 x ∨ cls (-phiK) x := by
    rcases c1 with h|h|h|h
    · exact Or.inl h
    · have bad := (sig false h nx).mpr xf;norm_num at bad
    · have bad := (sig false h nx).mpr xf;rw [val_phi] at bad;linarith [root_sizes.2.1]
    · exact Or.inr h
  have same : 0<valK true x ↔ 0<valK true (x-1) := by
    rw [map_sub,map_one]
    refine ⟨fun h => ?_,fun h => by linarith⟩
    by_contra! bad
    have neg := lt_of_le_of_ne bad (show valK true x-1≠0 by simpa using ((map_ne_zero (valK true)).mpr n1))
    have e1 := mul_neg_of_pos_of_neg h neg
    have e2 := mul_neg_of_neg_of_pos e1 (show 0<valK true x+rootV true by linarith [root_sizes.1])
    nlinarith only [e2,et,sq_nonneg (valK true y)]
  have classpos := fun c (h:cls c (x-1)) => (sig true h n1).trans same.symm
  rcases sx with h|h
  · have p : 0<valK true x := (sig true h nx).mp (by simp)
    rcases c2 with r|r|r|r
    · exact Or.inl ⟨h,r⟩
    · have bad := (classpos _ r).mpr p;norm_num at bad
    · exact Or.inr (Or.inl ⟨h,r⟩)
    · have bad := (classpos _ r).mpr p;simp at bad;linarith [root_sizes.1]
  · have p : ¬0<valK true x := by intro p; have bad := (sig true h nx).mpr p;simp at bad;linarith [root_sizes.1]
    rcases c2 with r|r|r|r
    · exact (p ((classpos _ r).mp (by simp))).elim
    · exact Or.inr (Or.inr (Or.inl ⟨h,r⟩))
    · exact (p ((classpos _ r).mp (by simp;linarith [root_sizes.1]))).elim
    · exact Or.inr (Or.inr (Or.inr ⟨h,r⟩))

end Legendre
end BealLayers.Golden

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

def bPoint (x:K) := ∃ y:K, y^2=x*(x-1)*(x+phiK)
def regular (x:K) := bPoint x ∧ ¬bListed x

private theorem regular_factors {x:K} (reg:regular x) :
    x≠0 ∧ x-1≠0 ∧ x+phiK≠0 := by
  obtain ⟨_,ne⟩ := reg
  refine ⟨fun h => ne (Or.inl h),fun h => ne (Or.inr (Or.inl (sub_eq_zero.mp h))),
    fun h => ne (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))))⟩

theorem double_squares {x:K} (reg:regular x) :
    IsSquare (bDup x) ∧ IsSquare (bDup x-1) ∧ IsSquare (bDup x+phiK) := by
  obtain ⟨x0,x1,xp⟩ := regular_factors reg
  obtain ⟨y,hy⟩ := reg.1
  have y0 : y≠0 := fun h => (mul_ne_zero (mul_ne_zero x0 x1) xp) (by simpa [h] using hy.symm)
  have den : 4*x*(x-1)*(x+phiK)=4*y^2 := by rw [hy]; ring
  dsimp only [bDup]
  rw [den]
  refine ⟨⟨(x^2+phiK)/(2*y),?_⟩,⟨(x^2-2*x-phiK)/(2*y),?_⟩,⟨(x^2+2*phiK*x-phiK)/(2*y),?_⟩⟩
  · field_simp; ring
  · field_simp; rw [hy]; ring
  · field_simp; rw [hy]; ring

theorem regular_double {x:K} (reg:regular x) : regular (bDup x) := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩,⟨u,hu⟩⟩ := double_squares reg
  refine ⟨⟨s*t*u,by rw [hs,←hs,ht,hu,hs]; ring⟩,?_⟩
  intro listed
  have sizes := root_sizes
  have xreg := reg.2
  rcases listed with e|e|e|e|e
  · have f := regular_factors reg
    have d0 : 4*x*(x-1)*(x+phiK)≠0 := by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) f.1) f.2.1) f.2.2
    have nz := (div_eq_zero_iff.mp e).resolve_right d0
    have h := congrArg (valK true) ((sq_eq_zero_iff.mp nz))
    simp only [map_add,map_pow,val_phi,map_zero] at h
    nlinarith only [h,sq_nonneg (valK true x),sizes.1]
  · obtain ⟨x0,x1,xp⟩ := regular_factors reg
    have den0 : 4*x*(x-1)*(x+phiK)≠0 := by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) x0) x1) xp
    have a := (div_eq_iff den0).mp e
    have sqr : (x^2-2*x-phiK)^2=0 := by linear_combination a
    have zz := sq_eq_zero_iff.mp sqr
    have eq : (x-1)^2=phiK^2 := by linear_combination zz-phi_square
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact xreg (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination h)))))
    · exact xreg (Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination h)))))
  · rw [e] at hs
    have h := congrArg (valK true) hs
    simp only [map_neg,val_phi,map_mul] at h
    nlinarith only [h,mul_self_nonneg (valK true s),sizes.1]
  · rw [e] at ht
    have h := congrArg (valK false) ht
    simp only [map_add,map_sub,map_one,val_phi,map_mul,add_sub_cancel_left] at h
    nlinarith only [h,mul_self_nonneg (valK false t),sizes.2.1]
  · rw [e] at ht
    have h := congrArg (valK true) ht
    simp only [map_add,map_sub,map_one,val_phi,map_mul] at h
    nlinarith only [h,mul_self_nonneg (valK true t),sizes.1]

theorem bheight_growth {a b a' b':G} {x:K} (reg:regular x)
    (b0:b≠0) (cop:IsRelPrime a b) (rep:x=embed a/embed b)
    (b'0:b'≠0) (cop':IsRelPrime a' b') (rep':bDup x=embed a'/embed b') :
    pairH a b^4≤400*pairH a' b' := by
  have xa := regular_factors reg
  have q0 : denB a b≠0 := by
    intro zero
    have h := beta_dup_fraction b0 rep
    rw [zero,map_zero,div_zero] at h
    exact (regular_factors (regular_double reg)).1 h
  have val := (beta_dup_fraction b0 rep).symm.trans rep'
  obtain ⟨g,ng,dg⟩ := reduced_pair_multiple q0 b'0 cop' val
  have dvd := beta_gcd cop (show g∣denB a b from ⟨_,dg⟩) (show g∣numB a b from ⟨_,ng⟩)
  have nd : g.norm∣(16:ℤ) := by
    obtain ⟨t,ht⟩ := dvd
    use t.norm
    rw [←map_mul,←ht]
    decide
  have lim : |(g.norm:ℝ)|≤16 := by
    have h := Nat.le_of_dvd (by decide : 0<(16:ℤ).natAbs) (Int.natAbs_dvd_natAbs.mpr nd)
    exact_mod_cast (show |g.norm|≤16 by exact_mod_cast (by simpa only [Int.natCast_natAbs] using (show (g.norm.natAbs:ℤ)≤16 by exact_mod_cast h)))
  obtain ⟨y,pt⟩ := reg.1
  have arch := gauss_arch b0 rep pt
  have raw := (pair_norm_le (numB a b) (denB a b)).1
  rw [ng,dg,pair_mul] at raw
  rw [ng] at arch
  have pos : 0≤pairH a' b' := (abs_nonneg _).trans (pair_norm_le a' b').1
  nlinarith only [arch,raw,mul_le_mul_of_nonneg_right lim pos]

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

private def sqTest (n:ℤ) := 0≤n ∧ n.toNat.sqrt^2=n.toNat
private def form (a b:ℤ) := a^2+a*b-b^2

private instance (n:ℤ) : Decidable (sqTest n) := inferInstanceAs (Decidable (0≤n ∧ n.toNat.sqrt^2=n.toNat))

private def checkTriple (a b d:ℤ) : Bool :=
  decide (d≠0 → (2*a+b-2*d)*d≥0 → sqTest (form a b) → sqTest (form (a-d) b) →
    sqTest (form a (b+d)) → a=d ∧ b=0)

private theorem terminal_table : ∀ A B C:Fin 19,
    checkTriple ((A.val:ℤ)-9) ((B.val:ℤ)-9) ((C.val:ℤ)-9)=true := by decide +kernel

private theorem to_test (n:ℤ) (hn:IsSquare (n:ℚ)) : sqTest n := by
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp hn
  unfold sqTest; rw [hw]
  refine ⟨mul_self_nonneg _,?_⟩
  have e : w*w=(w.natAbs*w.natAbs:ℕ) := by push_cast; rw [←sq,←sq,sq_abs]
  rw [e,Int.toNat_natCast,Nat.sqrt_eq,pow_two]

private theorem norm_test {z:G} {x:K} {d:ℤ} (e:embed z=x*(d:K)) (sqx:IsSquare x) :
    sqTest (form z.re z.im) := by
  have n : (embed z).norm=((form z.re z.im:ℤ):ℚ) := by
    simp [QuadraticAlgebra.norm_def,embed,form]; ring
  obtain ⟨t,ht⟩ := sqx
  have q := congrArg QuadraticAlgebra.norm e
  rw [n,ht,map_mul,map_mul,QuadraticAlgebra.norm_intCast] at q
  exact to_test _ ⟨t.norm*d,by rw [q]; ring⟩

private theorem bounded_coord (z:G) (ep:|valG true z|<10) (em:|valG false z|<10) :
    |z.re|<10 ∧ |z.im|<10 := by
  obtain ⟨a1,a2⟩ := abs_lt.mp ep
  obtain ⟨b1,b2⟩ := abs_lt.mp em
  change -10<(z.re:ℝ)+z.im*rootV true at a1
  change (z.re:ℝ)+z.im*rootV true<10 at a2
  change -10<(z.re:ℝ)+z.im*rootV false at b1
  change (z.re:ℝ)+z.im*rootV false<10 at b2
  have sizes := root_sizes
  have gap : 2<rootV true-rootV false := by
    dsimp [rootV]
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
    nlinarith [Real.sqrt_nonneg (5:ℝ)]
  have im : |(z.im:ℝ)|<10 := by
    have d : |(z.im:ℝ)*(rootV true-rootV false)|<20 := abs_lt.mpr ⟨by linarith,by linarith⟩
    rw [abs_mul,abs_of_pos (by linarith : 0<rootV true-rootV false)] at d
    by_contra! big
    nlinarith only [mul_le_mul_of_nonneg_right big (show 0≤rootV true-rootV false by linarith),d,gap]
  have re : |(z.re:ℝ)|<10 := by
    apply abs_lt.mpr
    rcases le_total (0:ℝ) z.im with plus|minus
    · have g := mul_nonneg plus (show 0≤rootV true by linarith [sizes.1])
      have h := mul_nonpos_of_nonneg_of_nonpos plus (show rootV false≤0 by linarith [sizes.2.1])
      exact ⟨by linarith,by linarith⟩
    · have g := mul_nonpos_of_nonpos_of_nonneg minus (show 0≤rootV true by linarith [sizes.1])
      have h := mul_nonneg_of_nonpos_of_nonpos minus (show rootV false≤0 by linarith [sizes.2.1])
      exact ⟨by linarith,by linarith⟩
  exact ⟨by exact_mod_cast re,by exact_mod_cast im⟩

private theorem norm_nonzero {b:G} (b0:b≠0) : b.norm≠0 := by
  intro hz
  have e := val_norm b
  rw [hz,Int.cast_zero] at e
  rcases mul_eq_zero.mp e with e|e
  all_goals apply b0; apply embed_zero_iff.mp; apply (valK _).injective; simpa only [valG,RingHom.comp_apply,map_zero] using e

theorem height_one_le {a b:G} (b0:b≠0) : 1≤pairH a b := by
  have n := Int.natAbs_pos.mpr (norm_nonzero b0)
  have h : (1:ℝ)≤|(b.norm:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|b.norm| by have := abs_pos.mpr (norm_nonzero b0); omega)
  exact h.trans (pair_norm_le a b).2

/-- The denominator and both coefficients of a golden ratio of small
projective height are bounded by nine. The norm-square tests then force
any such doubled elliptic point to have x-coordinate one. -/
theorem small_doubled {s:K} {a b:G} (reg:regular s) (b0:b≠0)
    (rep:bDup s=embed a/embed b) (small:pairH a b<10) : bDup s=1 := by
  let z:=a*star b
  let d:=b.norm
  have df : d≠0 := norm_nonzero b0
  have dK : (d:K)≠0 := by exact_mod_cast df
  have bd : |d|<10 := by exact_mod_cast ((pair_norm_le a b).2.trans_lt small)
  have zp : |valG true z|<10 := by
    apply lt_of_le_of_lt _ small
    dsimp [z]; rw [map_mul,abs_mul,val_conj]
    exact mul_le_mul (le_max_left ..) (le_max_right ..) (abs_nonneg _) ((abs_nonneg _).trans (le_max_left ..))
  have zm : |valG false z|<10 := by
    apply lt_of_le_of_lt _ small
    dsimp [z]; rw [map_mul,abs_mul,val_conj,mul_comm]
    exact mul_le_mul (le_max_right ..) (le_max_left ..) (abs_nonneg _) ((abs_nonneg _).trans (le_max_right ..))
  obtain ⟨za,zb⟩ := bounded_coord z zp zm
  have ez : embed z=bDup s*(d:K) := by
    have bb := mt embed_zero_iff.mp b0
    have n : (d:K)=embed (b*star b) := by
      rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,algebraMap_int_eq]
      change (d:K)=embed (d:G)
      rw [map_intCast]
    change embed (a*star b)=_
    rw [n,rep]; simp only [map_mul]; field_simp
  obtain ⟨a0,a1,a2⟩ := double_squares reg
  have s0 := norm_test ez a0
  have s1 := norm_test (z:=z-(d:G)) (d:=d) (x:=bDup s-1)
    (by rw [map_sub,map_intCast,ez]; ring) a1
  have s2 := norm_test (z:=z+(d:G)*phiG) (d:=d) (x:=bDup s+phiK)
    (by rw [map_add,map_mul embed (d:G) phiG,map_intCast,embed_phi,ez]; ring) a2
  have s1' : sqTest (form (z.re-d) z.im) := by simpa using s1
  have s2' : sqTest (form z.re (z.im+d)) := by simpa [phiG,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] using s2
  have trace : (2*z.re+z.im-2*d)*d≥0 := by
    obtain ⟨t,ht⟩ := a1
    have xx := congrArg (valK true) ht
    have yy := congrArg (valK false) ht
    simp only [map_sub,map_one,map_mul] at xx yy
    have xx' := congrArg (valK true) ez
    have yy' := congrArg (valK false) ez
    simp only [map_mul,map_intCast] at xx' yy'
    have ns : valK true (embed z)+valK false (embed z)=2*(z.re:ℝ)+z.im := by
      simp [valK,embed,rootV]; ring
    have tr : (2*(z.re:ℝ)+z.im-2*d)*(d:ℝ)=
        ((valK true t)^2+(valK false t)^2)*(d:ℝ)^2 := by
      rw [←ns,xx',yy']
      linear_combination (d:ℝ)^2*xx+(d:ℝ)^2*yy
    exact_mod_cast (show 0≤(2*(z.re:ℝ)+z.im-2*d)*(d:ℝ) by rw [tr]; positivity)
  have idx (x:ℤ) (hx:|x|<10) : ∃i:Fin 19, (i.val:ℤ)-9=x := by
    obtain ⟨l,r⟩ := abs_lt.mp hx
    exact ⟨⟨(x+9).toNat,by omega⟩,by change ((x+9).toNat:ℤ)-9=x; omega⟩
  obtain ⟨i,hi⟩ := idx _ za
  obtain ⟨j,hj⟩ := idx _ zb
  obtain ⟨k,hk⟩ := idx _ bd
  have cert := terminal_table i j k
  rw [hi,hj,hk] at cert
  obtain ⟨zr,zi⟩ := of_decide_eq_true cert df trace s0 s1' s2'
  have zg : z=(d:G) := by ext <;> simpa only [QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,Int.cast_id] using ‹_›
  rw [zg,map_intCast] at ez
  apply mul_right_cancel₀ dK
  simpa only [one_mul] using ez.symm

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

/-- For the golden Legendre curve, a rational four-torsion coset lift
of every unlisted point implies that the five specified x-coordinates
exhaust its affine golden-field points. -/
theorem all_points_listed_of_twisted_halving
    (lift:∀ x:K, regular x → ∃ u:K, regular u ∧
      bDup (bDup x)=bDup (bDup (bDup u))) {x:K} (pt:bPoint x) : bListed x := by
  by_contra unlisted
  have reg : regular x := ⟨pt,unlisted⟩
  let P (n:ℕ) := ∃s:K, regular s ∧ ∃a b:G, b≠0 ∧ IsRelPrime a b ∧
    bDup (bDup s)=embed a/embed b ∧ ⌊pairH a b⌋₊=n
  have ex : ∃n,P n := by
    obtain ⟨a,b,b0,cop,r⟩ := reduced_rep (bDup (bDup x))
    exact ⟨_,x,reg,a,b,b0,cop,r,rfl⟩
  classical
  obtain ⟨s,rs,a,b,b0,cop,rep,ht⟩ := Nat.find_spec ex
  obtain ⟨u,ru,e⟩ := lift s rs
  let v := bDup (bDup u)
  obtain ⟨p,q,q0,pr,qr⟩ := reduced_rep v
  have m := Nat.find_min' ex (show P ⌊pairH p q⌋₊ from ⟨u,ru,p,q,q0,pr,qr,rfl⟩)
  rw [←ht] at m
  have htq := height_one_le (a:=p) q0
  have lower := Nat.floor_le (show 0≤pairH p q by linarith)
  have upper := Nat.lt_floor_add_one (pairH a b)
  have mR : (⌊pairH a b⌋₊:ℝ)≤(⌊pairH p q⌋₊:ℝ) := by exact_mod_cast m
  have pre : bDup v=embed a/embed b := e ▸ rep
  have rv : regular v := regular_double (regular_double ru)
  have grow := bheight_growth rv q0 pr qr b0 cop pre
  have gr : pairH p q^4≤800*pairH p q := by linarith
  have cap : pairH p q<10 := by
    by_contra! high
    have e3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) high 3
    have e4 := mul_le_mul_of_nonneg_right e3 (by linarith : 0≤pairH p q)
    nlinarith only [gr,e4,high]
  have one := small_doubled (regular_double ru) q0 qr cap
  exact rv.2 (Or.inr (Or.inl one))

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.Legendre
open BetaHeight

private theorem phi0 : phiK≠0 := by intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK] at e
private theorem phi1 : phiK+1≠0 := by
  intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK,show (1:K).im=0 by rfl] at e

/-- Three square roots of the differences from the roots construct a half. -/
theorem square_coordinates_half {x:K} (r:regular x) (hx:cls 1 x) (h1:cls 1 (x-1)) :
    ∃ u:K,bPoint u ∧ bDup u=x := by
  obtain ⟨y,hy⟩ := r.1
  obtain ⟨a,ea⟩ := hx
  obtain ⟨b,eb⟩ := h1
  rw [one_mul] at ea eb
  have a0 : a≠0 := by intro h;apply r.2;left;simp [ea,h]
  have b0 : b≠0 := by intro h;apply r.2;right;left;apply sub_eq_zero.mp;simp [eb,h]
  let c := y/(a*b)
  have ec : c^2=x+phiK := by
    dsimp [c];rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero a0 b0)),mul_pow,←ea,←eb,hy];ring
  let u := (a+b)*(a+c)
  let v := (a+b)*(a+c)*(b+c)
  have eu : u-1=(a+b)*(b+c) := by dsimp [u]; linear_combination eb-ea
  have ep : u+phiK=(a+c)*(b+c) := by dsimp [u]; linear_combination -ec-ea
  have fp : v^2=u*(u-1)*(u+phiK) := by rw [eu,ep];dsimp [u,v];ring
  have av : a+b≠0 := by
    intro h;have hh:=mul_eq_zero_of_left h (a-b);apply (one_ne_zero (α:=K));linear_combination ea-eb+hh
  have ac : a+c≠0 := by
    intro h;apply phi0;have hh:=mul_eq_zero_of_left h (a-c);linear_combination -ea-ec-hh
  have bc : b+c≠0 := by
    intro h;apply phi1;have hh:=mul_eq_zero_of_left h (b-c);linear_combination -eb-ec-hh
  have nv : v≠0 := mul_ne_zero (mul_ne_zero av ac) bc
  have num : u^2+phiK=2*a*v := by
    have e1 : a^2-b^2=1 := by linear_combination eb-ea
    have e2 : a^2-c^2= -phiK := by linear_combination -ec-ea
    calc u^2+phiK = 2*a*v+(a^2-b^2)*(a^2-c^2)+phiK := by dsimp [u,v];ring
         _ = 2*a*v := by rw [e1,e2];ring
  refine ⟨u,⟨v,fp⟩,?_⟩
  rw [bDup,num,show 4*u*(u-1)*(u+phiK)=4*v^2 by rw [fp];ring]
  apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 nv))).mpr
  rw [ea];ring

def chordX (x y t s:K) := ((y-s)/(x-t))^2-(phiK-1)-x-t

private theorem chord_product {x t m k A B:K} (dif:x-t≠0)
    (e1:(m*x+k)^2=x*(x^2+A*x+B)) (e2:(m*t+k)^2=t*(t^2+A*t+B)) :
    x*t*(m^2-A-x-t)=k^2 := by
  apply mul_left_cancel₀ dif
  linear_combination t*e1-x*e2

theorem chord_square_classes {x y t s c d:K} (dif:x-t≠0)
    (p:y^2=x*(x-1)*(x+phiK)) (q:s^2=t*(t-1)*(t+phiK))
    (xx:cls c x) (tx:cls c t) (x1:cls d (x-1)) (t1:cls d (t-1))
    (x0:x≠0) (t0:t≠0) (xn:x-1≠0) (tn:t-1≠0) :
    cls 1 (chordX x y t s) ∧ cls 1 (chordX x y t s-1) := by
  let m := (y-s)/(x-t)
  let k := y-m*x
  have ex : m*x+k=y := by dsimp [k];ring
  have et : m*t+k=s := by
    have e : m*(x-t)=y-s := ((div_eq_iff dif).mp rfl).symm
    dsimp [k];linear_combination -e
  have cv : x*t*chordX x y t s=k^2 := chord_product (m:=m) (A:=phiK-1) (B:= -phiK) dif
    (by rw [ex,p];ring) (by rw [et,q];ring)
  have dm : (x-1)-(t-1)≠0 := by convert dif using 1 <;> ring
  have cv' := chord_product (x:=x-1) (t:=t-1) (m:=m) (k:=m+k) (A:=phiK+2) (B:=phiK+1) dm
    (by rw [show m*(x-1)+(m+k)=y by linear_combination ex,p];ring)
    (by rw [show m*(t-1)+(m+k)=s by linear_combination et,q];ring)
  have cv2 : (x-1)*(t-1)*(chordX x y t s-1)=(m+k)^2 := by
    change (x-1)*(t-1)*(m^2-(phiK-1)-x-t-1)=(m+k)^2
    linear_combination cv'
  have sq {X T J l C:K} (X0:X≠0) (T0:T≠0) (XI:cls C X) (TI:cls C T)
      (eq:X*T*J=l^2) : cls 1 J := by
    obtain ⟨u,hu⟩ := XI
    obtain ⟨v,hv⟩ := TI
    have dz : C*u*v≠0 := by
      intro h;apply mul_ne_zero X0 T0
      calc X*T=(C*u*v)^2 := by rw [hu,hv];ring
           _=0 := by rw [h];ring
    refine ⟨l/(C*u*v),?_⟩
    rw [one_mul,div_pow,eq_div_iff (pow_ne_zero 2 dz)]
    rw [hu,hv] at eq;linear_combination eq
  exact ⟨sq x0 t0 xx tx cv,sq xn tn x1 t1 cv2⟩

end BealLayers.Golden.Legendre

namespace BealLayers.Golden.Legendre
open BetaHeight

private theorem p_phi0 : phiK≠0 := by intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK] at e
private theorem p_phi1 : 1+phiK≠0 := by intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK,show (1:K).im=0 by rfl] at e
private theorem m_phi1 : 1-phiK≠0 := by intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK,show (1:K).im=0 by rfl] at e

theorem listed_double {x:K} (h:bListed x) : bListed (bDup x) := by
  have q (x:K) (rt:x^2-2*x-phiK=0) (dx:4*x*(x-1)*(x+phiK)≠0) : bDup x=1 := by
    apply (div_eq_iff dx).mpr
    linear_combination (x^2-2*x-phiK)*rt
  rcases h with h|h|h|h|h <;> subst x
  · left;simp [bDup]
  · left;simp [bDup]
  · left;simp [bDup]
  · right;left;apply q _ (by linear_combination phi_square)
    have z : 1+2*phiK≠0 := by intro hh;have e:=congrArg (valK true) hh;simp only [map_add,map_one,map_mul,map_ofNat,val_phi,map_zero] at e;linarith [root_sizes.1]
    have fp : (1+phiK)*(1+phiK-1)*(1+phiK+phiK)=(1+2*phiK)^2 := by
      linear_combination (2*phiK+1)*phi_square
    rw [show 4*(1+phiK)*(1+phiK-1)*(1+phiK+phiK) = 4*((1+phiK)*(1+phiK-1)*(1+phiK+phiK)) by ring,fp]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 z)
  · right;left;apply q _ (by linear_combination phi_square)
    have e : 4*(1-phiK)*(1-phiK-1)*(1-phiK+phiK)=4 := by linear_combination 4*phi_square
    rw [e];norm_num

theorem regular_of_beta_half {u z:K} (r:regular z) (p:bPoint u) (h:bDup u=z) : regular u :=
  ⟨p,fun l => r.2 (h ▸ listed_double l)⟩

/-- After translation by one of three listed torsion points all factors are
squares. Only fourfold invariance of these translations is needed. -/
theorem golden_points_of_shift_invariance
    (shift : ∀ {x y t s:K}, regular x → y^2=x*(x-1)*(x+phiK) →
        s^2=t*(t-1)*(t+phiK) → bListed t →
        regular (chordX x y t s) ∧ bDup (bDup (chordX x y t s))=bDup (bDup x))
    {x:K} (p:bPoint x) : bListed x := by
  apply all_points_listed_of_twisted_halving _ p
  intro X reg
  obtain ⟨Y,eY⟩ := reg.1
  have n0 : X≠0 := fun h => reg.2 (Or.inl h)
  have n1 : X-1≠0 := fun h => reg.2 (Or.inr (Or.inl (sub_eq_zero.mp h)))
  have branch {c d t s:K} (xc:cls c X) (xd:cls d (X-1)) (tc:cls c t) (td:cls d (t-1))
      (pt:s^2=t*(t-1)*(t+phiK)) (listed:bListed t) (tz:t≠0) (to':t-1≠0) :
      ∃u:K,regular u ∧ bDup (bDup X)=bDup (bDup (bDup u)) := by
    have df : X-t≠0 := fun h => reg.2 ((sub_eq_zero.mp h).symm ▸ listed)
    obtain ⟨rz,dup⟩ := shift reg eY pt listed
    obtain ⟨sx,ss⟩ := chord_square_classes df eY pt xc tc xd td n0 tz n1 to'
    obtain ⟨u,pu,hu⟩ := square_coordinates_half rz sx ss
    exact ⟨u,regular_of_beta_half rz pu hu,by rw [hu,dup]⟩
  rcases legendre_classes eY n0 n1 with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · obtain ⟨u,pu,hu⟩ := square_coordinates_half reg h k
    exact ⟨u,regular_of_beta_half reg pu hu,by rw [hu]⟩
  · refine branch (t:=1+phiK) (s:=1+2*phiK) h k ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨phiK,by linear_combination -phi_square⟩
    · exact ⟨1,by ring⟩
    · linear_combination -(2*phiK+1)*phi_square
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact p_phi1
    · simpa using p_phi0
  · refine branch (t:= -phiK) (s:=0) h k ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨1,by ring⟩
    · exact ⟨phiK,by linear_combination phi_square⟩
    · ring
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact neg_ne_zero.mpr p_phi0
    · intro hh;apply p_phi1;linear_combination -hh
  · refine branch (t:=1-phiK) (s:=1) h k ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨phiK-1,by linear_combination (phiK-1)*phi_square⟩
    · exact ⟨1,by ring⟩
    · linear_combination -phi_square
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact m_phi1
    · intro hh;apply p_phi0;linear_combination -hh

end BealLayers.Golden.Legendre

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden WeierstrassCurve.Affine

def model : WeierstrassCurve K := ⟨0,phiK-1,0,-phiK,0⟩
instance : model.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩

private theorem eq_model {x y:K} : model.toAffine.Equation x y ↔ y^2=x*(x-1)*(x+phiK) := by
  rw [equation_iff]
  change y^2+0*x*y+0*y=x^3+(phiK-1)*x^2+(-phiK)*x+0 ↔ _
  constructor <;> intro e <;> linear_combination e

def xx : model.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x

private theorem bd_tors {t:K} (h:bListed t) : bDup t=0 ∨ bDup t=1 := by
  rcases h with h|h|h|h|h <;> subst t <;> decide +kernel

private theorem point_x (P:model.toAffine.Point) : bPoint (xx P) := by
  cases P with
  | zero => exact ⟨0,by simp [xx]⟩
  | some x y h => exact ⟨y,eq_model.mp h.1⟩

private theorem double_x (P:model.toAffine.Point) : xx (P+P)=bDup (xx P) := by
  cases P with
  | zero => change (0:K)=bDup 0; decide +kernel
  | some x y h =>
    have hp: y^2=x*(x-1)*(x+phiK) := (eq_model (x:=x) (y:=y)).mp h.1
    by_cases z:y=0
    · subst y
      rw [Point.add_self_of_Y_eq (by simp [model,negY])]
      change 0=bDup x
      have e : 4*x*(x-1)*(x+phiK)=0 := by linear_combination -4*hp
      simp [bDup,e]
    · have n:y≠model.toAffine.negY x y := by
        simp only [negY,model,zero_mul,sub_zero]
        intro e; apply z; linear_combination (1/2:K)*e
      rw [Point.add_self_of_Y_ne n]
      change model.toAffine.addX x x (model.toAffine.slope x x y y)=bDup x
      rw [slope_of_Y_ne rfl n]
      change ((3*x^2+2*(phiK-1)*x+(-phiK)-0*y)/(y-(-y-0*x-0)))^2+
        0*((3*x^2+2*(phiK-1)*x+(-phiK)-0*y)/(y-(-y-0*x-0)))-(phiK-1)-x-x=bDup x
      have d0 : x*(x-1)*(x+phiK)≠0 := by rw [←hp]; exact pow_ne_zero _ z
      have d4 : 4*x*(x-1)*(x+phiK)≠0 := by rw [show 4*x*(x-1)*(x+phiK)=4*(x*(x-1)*(x+phiK)) by ring]; exact mul_ne_zero (by norm_num) d0
      simp only [zero_mul,sub_zero,add_zero,sub_neg_eq_add,←two_mul]
      dsimp [bDup]
      rw [show 4*x*(x-1)*(x+phiK)=4*y^2 by linear_combination -4*hp]
      field_simp
      rw [hp];ring

private theorem double_zero (P:model.toAffine.Point) (h:xx P=0 ∨ xx P=1) : P+P=0 := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    change x=0 ∨ x=1 at h
    have e: y^2=x*(x-1)*(x+phiK) := (eq_model (x:=x) (y:=y)).mp hxy.1
    have z:y=0 := by
      rcases h with h|h <;> rw [h] at e <;> simpa using e
    subst y
    exact Point.add_self_of_Y_eq (by simp [model,negY])

private theorem four_zero (P:model.toAffine.Point) (h:bListed (xx P)) : 4 • P=0 := by
  have z:=double_zero (P+P) (by rw [double_x]; exact bd_tors h)
  rw [←z]; abel

def shiftX (x y t s:K) := ((y-s)/(x-t))^2-(phiK-1)-x-t

theorem shift_regular_eq {x y t s:K} (reg:regular x) (hp:y^2=x*(x-1)*(x+phiK))
    (ht:s^2=t*(t-1)*(t+phiK)) (lst:bListed t) :
    regular (shiftX x y t s) ∧ bDup (bDup (shiftX x y t s))=bDup (bDup x) := by
  have ne:x≠t := by rintro rfl; exact reg.2 lst
  let P:model.toAffine.Point:=Point.mk (x:=x) (y:=y) ((eq_model (x:=x) (y:=y)).mpr hp)
  let T:model.toAffine.Point:=Point.mk (x:=t) (y:=s) ((eq_model (x:=t) (y:=s)).mpr ht)
  have e:xx (P+T)=shiftX x y t s := by
    dsimp only [P,T,Point.mk]
    rw [Point.add_some (fun h => ne h.1)]
    change model.toAffine.addX x t (model.toAffine.slope x t y s)=_
    rw [slope_of_X_ne ne]
    simp [addX,model,shiftX]
  have d (Q:model.toAffine.Point) : xx (4 • Q)=bDup (bDup (xx Q)) := by
    rw [show 4 • Q=(Q+Q)+(Q+Q) by abel,double_x,double_x]
  have same:4 • (P+T)=4 • P := by rw [nsmul_add,four_zero T lst,add_zero]
  have v:=congrArg xx same
  rw [d,d,e] at v
  refine ⟨⟨e ▸ point_x _,?_⟩,v⟩
  intro bad
  have listed:bListed (bDup (bDup (shiftX x y t s))) := by
    rcases bd_tors bad with h|h <;> rw [h] <;> left <;> decide +kernel
  rw [v] at listed
  exact (regular_double (regular_double reg)).2 listed

theorem regular_of_half {u z:K} (r:regular z) (p:bPoint u) (h:bDup u=z) : regular u := by
  refine ⟨p,?_⟩
  intro hu
  rcases bd_tors hu with v|v
  · exact r.2 (Or.inl (h.symm.trans v))
  · exact r.2 (Or.inr (Or.inl (h.symm.trans v)))

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.Legendre
open BetaHeight

/-- The five possible affine abscissae over the real quadratic field of
discriminant five for the Legendre model in the fifth-power descent. -/
theorem golden_legendre_points {x y:K} (pt:y^2=x*(x-1)*(x+phiK)) :
    x=0 ∨ x=1 ∨ x= -phiK ∨ x=1+phiK ∨ x=1-phiK :=
  golden_points_of_shift_invariance (fun r a b t => shift_regular_eq r a b t) ⟨y,pt⟩

end BealLayers.Golden.Legendre

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

/-- Poonen's primitive signed fifth-power theorem for a square on the right. -/
theorem signed_fifths_no_square {x y z:ℤ} (xn:x≠0) (yn:y≠0) (zn:z≠0) (co:IsCoprime x y) :
    x^5+y^5≠z^2 := by
  intro eq
  have pts:beta_points:=fun _ _ h => Legendre.golden_legendre_points h
  rcases square_cover xn yn zn co eq with h|h
  · exact fifth_pair_square_from_linear_square pts xn yn zn co eq h
  · exact fifth_pair_square_from_linear_square pts yn xn zn co.symm ((add_comm ..).trans eq) h

/-- Any positive even output exponent, including a marked fourth power. -/
theorem signed_fifths_no_even {x y z:ℤ} {n:ℕ} (xn:x≠0) (yn:y≠0) (zn:z≠0) (co:IsCoprime x y)
    (en:Even n) : x^5+y^5≠z^n := by
  obtain ⟨k,hk⟩:=en
  intro h
  exact signed_fifths_no_square xn yn (pow_ne_zero k zn) co (by simpa [hk,pow_add,pow_two] using h)

theorem signed_fifths_no_even_difference {x y z:ℤ} {n:ℕ} (xn:x≠0) (yn:y≠0) (zn:z≠0)
    (co:IsCoprime x y) (en:Even n) : x^5-y^5≠z^n := by
  intro h
  apply signed_fifths_no_even xn (neg_ne_zero.mpr yn) zn co.neg_right en
  linear_combination h

end BealLayers.QuinticTransfer

namespace BealLayers.Golden
open BetaHeight

private def cycl (x y:ℤ) := x^4-x^3*y+x^2*y^2-x*y^3+y^4
def gFactor (x y:ℤ) : G := ⟨x^2+y^2,-x*y⟩

private theorem data_cycl {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^4) :
    ∃ a b:ℤ, x+y=a^4 ∧ cycl x y=b^4 ∧ IsCoprime (5*(x*y)^2) (cycl x y) := by
  have un : ¬(5:ℤ)∣x+y := fun h => PhiFive.ramified_fifth_pair_even_output cp h (by decide : Even 4) nz eq
  have cf : IsCoprime (5:ℤ) (x+y) := Int.isCoprime_iff_nat_coprime.mpr (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => un (Int.natAbs_dvd_natAbs.mp h)))
  have ly : IsCoprime (x+y) y := by obtain ⟨a,b,ab⟩ := cp; exact ⟨a,b-a,by linear_combination ab⟩
  have cxy : IsCoprime (x+y) (cycl x y) := by
    obtain ⟨a,b,ab⟩ := cf.symm.mul_right (ly.pow_right (n:=4))
    exact ⟨a-b*(x^3-2*x^2*y+3*x*y^2-4*y^3),b,by dsimp [cycl];linear_combination ab⟩
  have fc : IsCoprime (5:ℤ) (cycl x y) := by
    obtain ⟨a,b,ab⟩ := cf.pow_right (n:=4)
    exact ⟨a+b*x*y*(x^2+x*y+y^2),b,by dsimp [cycl];linear_combination ab⟩
  have cx (A B:ℤ) (c:IsCoprime A B) : IsCoprime A (cycl A B) := by
    obtain ⟨a,b,ab⟩ := c.pow_right (n:=4)
    exact ⟨a-b*(A^3-A^2*B+A*B^2-B^3),b,by dsimp [cycl];linear_combination ab⟩
  have cy : IsCoprime y (cycl x y) := by convert cx y x cp.symm using 1; dsimp [cycl];ring
  have cs := fc.mul_left (((cx x y cp).mul_left cy).pow_left (m:=2))
  have fac : (x+y)*cycl x y=z^4 := by dsimp [cycl]; linear_combination eq
  have fn : (x+y).natAbs*(cycl x y).natAbs=z.natAbs^4 := by simpa only [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs fac
  have natco := Int.isCoprime_iff_nat_coprime.mp cxy
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr natco.gcd_eq_one) fn
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr natco.symm.gcd_eq_one) ((mul_comm ..).trans fn)
  have fp : 0≤cycl x y := by dsimp [cycl];nlinarith only [sq_nonneg (2*x^2-x*y),sq_nonneg (x*y-2*y^2),sq_nonneg (x*y)]
  have lp : 0≤x+y := by
    by_contra! n
    have p := mul_nonpos_of_nonpos_of_nonneg n.le fp
    rw [fac] at p
    exact (pow_pos (sq_pos_of_ne_zero nz) 2).not_ge (by linear_combination p)
  refine ⟨a,b,?_,?_,cs⟩
  · simpa only [Int.natCast_natAbs,abs_of_nonneg lp,Nat.cast_pow] using congrArg (fun v:ℕ => (v:ℤ)) ha
  · simpa only [Int.natCast_natAbs,abs_of_nonneg fp,Nat.cast_pow] using congrArg (fun v:ℕ => (v:ℤ)) hb

private theorem raw_golden_fourth {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^4) :
    ∃ (a:ℤ) (w:G), x+y=a^4 ∧ (gFactor x y=w^4 ∨ gFactor x y=phiG^2*w^4) := by
  obtain ⟨a,b,lin,norm,cop⟩ := data_cycl cp nz eq
  let α := gFactor x y
  have nr : α.norm=cycl x y := by rw [golden_norm];dsimp [α,gFactor,cycl];ring
  have gc : IsRelPrime α (star α) := by
    intro d da db
    have dd := dvd_pow (dvd_sub da db) (by decide : (2:ℕ)≠0)
    have df : d∣((cycl x y:ℤ):G) := by
      have h := dvd_mul_of_dvd_left da (star α)
      rwa [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,nr,algebraMap_int_eq] at h
    have dif : (α-star α)^2=((5*(x*y)^2:ℤ):G) := by
      ext <;> simp [α,gFactor,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
        show (5:G).re=5 by rfl,show (5:G).im=0 by rfl] <;> ring
    rw [dif] at dd
    exact (cop.map (Int.castRingHom G)).isRelPrime dd df
  have pos (s:Bool) : 0<valG s α := by
    have upper : rootV true≤2 := by dsimp [rootV]; have := Real.sq_sqrt (by norm_num : (0:ℝ)≤5); nlinarith
    have bound : (rootV s)^2<4 := by rw [root_sq];cases s <;> linarith [root_sizes.2.1]
    have ne : x≠0 ∨ y≠0 := by by_contra! bad; rw [bad.1,bad.2] at eq; exact (pow_ne_zero 4 nz) (by simpa using eq.symm)
    have hh : 0<(x:ℝ)^2+(y:ℝ)^2 := by
      rcases ne with h|h
      · nlinarith [sq_pos_of_ne_zero (show (x:ℝ)≠0 by exact_mod_cast h),sq_nonneg (y:ℝ)]
      · nlinarith [sq_pos_of_ne_zero (show (y:ℝ)≠0 by exact_mod_cast h),sq_nonneg (x:ℝ)]
    have sp := mul_pos (sub_pos.mpr bound) hh
    dsimp [α,gFactor,valG,valK,embed]
    push_cast
    nlinarith only [sp,sq_nonneg (2*(x:ℝ)-rootV s*y),sq_nonneg (2*(y:ℝ)-rootV s*x)]
  obtain ⟨w,hw⟩ := golden_positive_fourth gc (nr.trans norm) (pos true) (pos false)
  exact ⟨a,w,lin,hw⟩

private theorem no_even_factor {x y:ℤ} (cp:IsCoprime x y) : ¬ (2:G)∣gFactor x y := by
  rintro ⟨d,h⟩
  have r := congrArg QuadraticAlgebra.re h
  have i := congrArg QuadraticAlgebra.im h
  simp [gFactor,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (2:G).re=2 by rfl,show (2:G).im=0 by rfl] at r i
  have r' := congrArg (fun v:ℤ => (v:ZMod 2)) r
  have i' := congrArg (fun v:ℤ => (v:ZMod 2)) i
  push_cast at r' i'
  obtain ⟨m,n,mn⟩ := cp
  have e := congrArg (fun v:ℤ => (v:ZMod 2)) mn
  push_cast at e
  have loc : ∀ x y:ZMod 2, x^2+y^2=0 → -x*y=0 → x=0 ∧ y=0 := by decide
  rw [show (2:ZMod 2)=0 by decide,zero_mul] at r' i'
  obtain ⟨h1,h2⟩ := loc x y r' (by simpa only [neg_mul] using i')
  simp [h1,h2] at e

private def r4 (m n:ℤ) := m^4+6*m^2*n^2+4*m*n^3+2*n^4
private def i4 (m n:ℤ) := 4*m^3*n+6*m^2*n^2+8*m*n^3+3*n^4

private theorem re_im_fourth (w:G) :
    (w^4).re=r4 w.re w.im ∧ (w^4).im=i4 w.re w.im := by
  constructor <;> simp only [r4,i4,pow_succ w,pow_zero,one_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring

private theorem even_of_mod16 {m:ℤ} (h:8*(m:ZMod 16)=0) : (2:ℤ)∣m := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (8*m) 16).mp (by push_cast;exact h)
  exact ⟨k,by norm_num at hk;omega⟩

private theorem clean_fourth {x y a:ℤ} {w:G} (cp:IsCoprime x y) (lin:x+y=a^4)
    (hw:gFactor x y=w^4 ∨ gFactor x y=phiG^2*w^4) :
    gFactor x y=w^4 ∧ ¬(2:ℤ)∣w.re ∧ (4:ℤ)∣w.im := by
  have prim : ¬(8*(w.re:ZMod 16)=0 ∧ 8*(w.im:ZMod 16)=0) := by
    rintro ⟨m,n⟩
    obtain ⟨b,hb⟩ := even_of_mod16 m
    obtain ⟨c,hc⟩ := even_of_mod16 n
    have wr : w=2*(⟨b,c⟩:G) := by ext <;> simp [hb,hc,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (2:G).re=2 by rfl,show (2:G).im=0 by rfl]
    apply no_even_factor cp
    rcases hw with eq|eq
    · exact ⟨8*(⟨b,c⟩:G)^4, by rw [eq,wr];ring⟩
    · exact ⟨8*phiG^2*(⟨b,c⟩:G)^4,by rw [eq,wr];ring⟩
  have rhs : (gFactor x y).re-2*(gFactor x y).im=a^8 := by
    dsimp [gFactor]
    linear_combination (x+y+a^4)*lin
  let m : ZMod 16 := w.re
  let n : ZMod 16 := w.im
  let R := m^4+6*m^2*n^2+4*m*n^3+2*n^4
  let I := 4*m^3*n+6*m^2*n^2+8*m*n^3+3*n^4
  have r16 : ((w^4).re:ZMod 16)=R := by rw [(re_im_fourth w).1];simp [r4,R,m,n]
  have i16 : ((w^4).im:ZMod 16)=I := by rw [(re_im_fourth w).2];simp [i4,I,m,n]
  have eighth : ∀ t:ZMod 16,t^8=0 ∨ t^8=1 := by decide
  have e := congrArg (fun v:ℤ => (v:ZMod 16)) rhs
  push_cast at e
  rcases hw with h|h
  · rw [h,r16,i16] at e
    have cert : ∀ (m n:ZMod 16), let R:=m^4+6*m^2*n^2+4*m*n^3+2*n^4
                                  let I:=4*m^3*n+6*m^2*n^2+8*m*n^3+3*n^4
                                  (R-2*I=0 ∨ R-2*I=1) → ¬(8*m=0 ∧ 8*n=0) → (8*m≠0 ∧ 4*n=0) := by decide +kernel
    obtain ⟨mo,nd⟩ := cert m n (e ▸ eighth a) prim
    refine ⟨h,?_,?_⟩
    · rintro ⟨k,hk⟩
      apply mo
      dsimp [m];rw [hk];push_cast;rw [←mul_assoc,show (8:ZMod 16)*2=0 by decide,zero_mul]
    · obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*w.im) 16).mp (by push_cast;exact nd)
      exact ⟨k,by norm_num at hk;omega⟩
  · rw [h,show phiG^2=(⟨1,1⟩:G) by decide,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at e
    dsimp at e
    push_cast at e
    rw [r16,i16] at e
    have cert : ∀ (m n:ZMod 16), let R:=m^4+6*m^2*n^2+4*m*n^3+2*n^4
                                  let I:=4*m^3*n+6*m^2*n^2+8*m*n^3+3*n^4
                                  (R+I-2*(R+2*I)=0 ∨ R+I-2*(R+2*I)=1) → (8*m=0 ∧ 8*n=0) := by decide +kernel
    have et : R+I-2*(R+2*I)=(a:ZMod 16)^8 := by linear_combination e
    exact False.elim (prim (cert m n (et ▸ eighth a)))

/-- For a primitive signed sum of two fifth powers which is a nonzero fourth
power, the real quadratic factor of x+ζy is an actual fourth power.
One input vanishes modulo sixteen and the other is one modulo sixteen. -/
theorem signed_fifths_fourth_golden {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^4) :
    ∃ (a:ℤ) (w:G), x+y=a^4 ∧
      (⟨x^2+y^2-x*y,x*y⟩:G)=w^4 ∧ ¬(2:ℤ)∣w.re ∧ (4:ℤ)∣w.im ∧
      ((x%16=1 ∧ y%16=0) ∨ (y%16=1 ∧ x%16=0)) := by
  obtain ⟨a,v,h,raw⟩ := raw_golden_fourth cp nz eq
  obtain ⟨hv,mo,⟨k,hk⟩⟩ := clean_fourth cp h raw
  have ne : (16:ℤ)∣x*y := by
    have ih := congrArg QuadraticAlgebra.im hv
    rw [(re_im_fourth v).2] at ih
    change -x*y=i4 v.re v.im at ih
    dsimp [i4] at ih
    rw [hk] at ih
    exact ⟨-(v.re^3*k+6*v.re^2*k^2+32*v.re*k^3+48*k^4),by linear_combination -ih⟩
  have pp : ¬(8*(x:ZMod 16)=0 ∧ 8*(y:ZMod 16)=0) := fun s =>
    (show ¬IsUnit (2:ℤ) by decide) (cp.isRelPrime (even_of_mod16 s.1) (even_of_mod16 s.2))
  have xy := (ZMod.intCast_zmod_eq_zero_iff_dvd (x*y) 16).mpr ne
  have hh := congrArg (fun u:ℤ => (u:ZMod 16)) h
  push_cast at xy hh
  have loc : ∀ x y a:ZMod 16, ¬(8*x=0 ∧ 8*y=0) → x*y=0 → x+y=a^4 →
      (x=1 ∧ y=0) ∨ (y=1 ∧ x=0) := by decide +kernel
  have residues := loc x y a pp xy hh
  have rem (t:ℤ) (r:ℕ) (small:r<16) (q:(t:ZMod 16)=(r:ZMod 16)) : t%16=r := by
    have vv := congrArg (fun u:ZMod 16 => (u.val:ℤ)) q
    rw [ZMod.val_intCast,ZMod.val_natCast_of_lt small] at vv
    exact vv
  refine ⟨a,star v,h,?_,?_,?_,?_⟩
  · rw [←star_pow,←hv];ext <;> simp [gFactor] <;> ring
  · change ¬(2:ℤ)∣v.re+1*v.im
    intro d
    apply mo
    simpa using dvd_sub d (show (2:ℤ)∣1*v.im from ⟨2*k, by rw [hk];ring⟩)
  · exact ⟨-k,by change -v.im=4*(-k);rw [hk];ring⟩
  · rcases residues with ⟨x1,y0⟩|⟨y1,x0⟩
    · left;exact ⟨rem x 1 (by decide) (by simpa using x1),rem y 0 (by decide) (by simpa using y0)⟩
    · right;exact ⟨rem y 1 (by decide) (by simpa using y1),rem x 0 (by decide) (by simpa using x0)⟩

theorem signed_quartic_fifth_norm_coprime {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^4) : IsCoprime (5*(x*y)^2) (x^4-x^3*y+x^2*y^2-x*y^3+y^4) := by
  obtain ⟨_,_,_,_,h⟩ := data_cycl cp nz eq
  exact h

end BealLayers.Golden
