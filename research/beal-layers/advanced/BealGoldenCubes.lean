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

namespace BealLayers.Golden.CubeTransfer
def GClass3 (x:G) := ∃ w:G, x=w^3 ∨ x=phiG*w^3 ∨ x=phiG^2*w^3

private theorem undo3 {x:G} (i:Bool) (rep:GClass3 ((if i then phiG else iphiG)*x)) : GClass3 x := by
  have kill (w:G) : phiG*(iphiG*w)=w := by rw [←mul_assoc,phi_inverse,one_mul]
  have kill' (w:G) : iphiG*(phiG*w)=w := by rw [←mul_assoc,mul_comm iphiG,phi_inverse,one_mul]
  cases i
  · obtain ⟨w,h|h|h⟩ := rep
    · refine ⟨w,Or.inr (Or.inl ?_)⟩;rw [←kill x];exact congrArg (phiG*·) h
    · refine ⟨w,Or.inr (Or.inr ?_)⟩;change iphiG*x=phiG*w^3 at h;rw [←kill x,h];ring
    · refine ⟨phiG*w,Or.inl ?_⟩;change iphiG*x=phiG^2*w^3 at h;rw [←kill x,h];ring
  · obtain ⟨w,h|h|h⟩ := rep
    · refine ⟨iphiG*w,Or.inr (Or.inr ?_)⟩
      change phiG*x=w^3 at h;rw [←kill' x,h]
      linear_combination -(iphiG*w^3)*(phiG*iphiG+1)*phi_inverse
    · refine ⟨w,Or.inl ?_⟩
      change phiG*x=phiG*w^3 at h;rw [←kill' x,h]
      linear_combination w^3*phi_inverse
    · refine ⟨w,Or.inr (Or.inl ?_)⟩
      change phiG*x=phiG^2*w^3 at h;rw [←kill' x,h]
      linear_combination (phiG*w^3)*phi_inverse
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

private theorem small {x:G} (bd:|x.im|≤1) (hn:|x.norm|=1) : GClass3 x := by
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
    | (refine ⟨-1,?_⟩; decide)
    | (refine ⟨phiG,?_⟩; decide)
    | (refine ⟨-phiG,?_⟩; decide)
    | (refine ⟨iphiG,?_⟩; decide)
    | (refine ⟨-iphiG,?_⟩; decide)

theorem golden_unit_cube_class {x:G} (h : IsUnit x) : GClass3 x := by
  have nunit := h.map QuadraticAlgebra.norm
  have hn : |x.norm|=1 := by rcases Int.isUnit_iff.mp nunit with hh|hh <;> simp [hh]
  generalize he : x.im.natAbs=n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases base : |x.im|≤1
    · exact small base hn
    have shrink (u : G) (un : IsUnit u) (lt : |(u*x).im| < |x.im|) : GClass3 (u*x) := by
      have hh := un.mul h
      have nabs : |(u*x).norm|=1 := by rcases Int.isUnit_iff.mp (hh.map QuadraticAlgebra.norm) with e|e <;> simp [e]
      apply ih (u*x).im.natAbs ?_ hh (hh.map QuadraticAlgebra.norm) nabs rfl
      rw [←he]; exact_mod_cast (show ((u*x).im.natAbs:ℤ)<(x.im.natAbs:ℤ) by simpa only [Int.natCast_natAbs] using lt)
    have uu : IsUnit phiG := isUnit_iff_exists_inv.mpr ⟨iphiG,phi_inverse⟩
    have iv : IsUnit iphiG := isUnit_iff_exists_inv.mpr ⟨phiG,(mul_comm ..).trans phi_inverse⟩
    rcases shrinks (lt_of_not_ge base) (by rwa [←golden_norm x]) with left|right
    · exact undo3 false (shrink iphiG iv (by simpa [iphiG,QuadraticAlgebra.im_mul] using left))
    · exact undo3 true (shrink phiG uu (by simpa [phiG,QuadraticAlgebra.im_mul] using right))

end BealLayers.Golden.CubeTransfer

namespace BealLayers.Golden.CubeTransfer


private def cycl (x y:ℤ) := x^4-x^3*y+x^2*y^2-x*y^3+y^4
private def gFactor (x y:ℤ) : G := ⟨x^2+y^2,-x*y⟩

private theorem data_cycl {x y z:ℤ} (cp:IsCoprime x y) (un:¬(5:ℤ)∣x+y) (eq:x^5+y^5=z^3) :
    ∃ a b:ℤ, x+y=a^3 ∧ cycl x y=b^3 ∧ IsCoprime (5*(x*y)^2) (cycl x y) := by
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
  have fac : (x+y)*cycl x y=z^3 := by dsimp [cycl]; linear_combination eq
  have fn : (x+y).natAbs*(cycl x y).natAbs=z.natAbs^3 := by simpa only [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs fac
  have natco := Int.isCoprime_iff_nat_coprime.mp cxy
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr natco.gcd_eq_one) fn
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr natco.symm.gcd_eq_one) ((mul_comm ..).trans fn)
  have fp : 0≤cycl x y := by dsimp [cycl];nlinarith only [sq_nonneg (2*x^2-x*y),sq_nonneg (x*y-2*y^2),sq_nonneg (x*y)]
  obtain ⟨a,ha⟩ : ∃a:ℤ,x+y=a^3 := by
    have te := Int.natAbs_eq_natAbs_iff.mp (show (x+y).natAbs=((a:ℤ)^3).natAbs by simpa only [Int.natAbs_pow,Int.natAbs_natCast] using ha)
    rcases te with t|t
    · exact ⟨(a:ℤ),t⟩
    · exact ⟨-(a:ℤ),by rw [t];ring⟩
  refine ⟨a,b,ha,?_,cs⟩
  simpa only [Int.natCast_natAbs,abs_of_nonneg fp,Nat.cast_pow] using congrArg (fun v:ℕ => (v:ℤ)) hb

private theorem raw_golden_cube {x y z:ℤ} (cp:IsCoprime x y) (un:¬(5:ℤ)∣x+y) (eq:x^5+y^5=z^3) :
    ∃ (a:ℤ) (w:G), x+y=a^3 ∧ (gFactor x y=w^3 ∨ gFactor x y=phiG*w^3 ∨ gFactor x y=phiG^2*w^3) := by
  obtain ⟨a,b,lin,norm,cop⟩ := data_cycl cp un eq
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
  have fac : α*star α=(b:G)^3 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,nr,norm,map_pow,algebraMap_int_eq]
    rfl
  let := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨v,e,ee⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr gc) fac
  obtain ⟨r,h|h|h⟩ := golden_unit_cube_class e.isUnit
  all_goals refine ⟨a,v*r,lin,?_⟩
  all_goals change α=_ ∨ α=_ ∨ α=_
  all_goals rw [←ee,h]
  · left;ring
  · right;left;ring
  · right;right;ring

private def baseR {R:Type*} [CommRing R] (m n:R) := m^3+3*m*n^2+n^3
private def baseI {R:Type*} [CommRing R] (m n:R) := 3*m^2*n+3*m*n^2+2*n^3
private def coR {R:Type*} [CommRing R] (d e m n:R) := d*baseR m n+e*baseI m n
private def coI {R:Type*} [CommRing R] (d e m n:R) := d*baseI m n+e*baseR m n+e*baseI m n

private def contact9 (A B:ZMod 9) := 3*A≠0 ∧ (A-2*B=0 ∨ A-2*B=1) ∧
    (A+2*B=0 ∨ A+2*B=1 ∨ A+2*B=4 ∨ A+2*B=7)
private instance (A B:ZMod 9) : Decidable (contact9 A B) := by unfold contact9;infer_instance

private theorem contact_nine {x y a:ℤ} (cp:IsCoprime x y) (linear:x+y=a^3) :
    contact9 ((x:ZMod 9)^2+y^2) (-(x:ZMod 9)*y) := by
  have pp : ¬(3*(x:ZMod 9)=0 ∧ 3*(y:ZMod 9)=0) := by
    have cv (v:ℤ) (h:3*(v:ZMod 9)=0) : (3:ℤ)∣v := by
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*v) 9).mp (by push_cast;exact h)
      exact ⟨k,by norm_num at hk;omega⟩
    exact fun h => (show ¬IsUnit (3:ℤ) by decide) (cp.isRelPrime (cv x h.1) (cv y h.2))
  have qq : ∀ x y:ZMod 9, ¬(3*x=0 ∧ 3*y=0) → 3*(x^2+y^2)≠0 := by decide
  have six : ∀r:ZMod 9, r^6=0 ∨ r^6=1 := by decide
  have sq : ∀r:ZMod 9, r^2=0 ∨ r^2=1 ∨ r^2=4 ∨ r^2=7 := by decide
  have L := congrArg (fun n:ℤ=>(n:ZMod 9)) linear
  push_cast at L
  refine ⟨qq x y pp,?_,?_⟩
  · rw [show (x:ZMod 9)^2+y^2-2*(-x*y)=((x:ZMod 9)+y)^2 by ring,L,←pow_mul];exact six a
  · rw [show (x:ZMod 9)^2+y^2+2*(-x*y)=((x:ZMod 9)-y)^2 by ring];exact sq _

private theorem coefficient_lift {x y:ℤ} {d w:G} (mark:gFactor x y=d*w^3) :
    (x:ZMod 9)^2+y^2=coR (R:=ZMod 9) d.re d.im w.re w.im ∧ -(x:ZMod 9)*y=coI (R:=ZMod 9) d.re d.im w.re w.im := by
  have re := congrArg QuadraticAlgebra.re mark
  have im := congrArg QuadraticAlgebra.im mark
  simp only [gFactor,pow_succ w,pow_zero,one_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at re im
  have rr := congrArg (fun i:ℤ=>(i:ZMod 9)) re
  have ii := congrArg (fun i:ℤ=>(i:ZMod 9)) im
  push_cast at rr ii
  constructor <;> dsimp [coR,coI,baseI,baseR]
  · linear_combination rr
  · linear_combination ii

/-- The unramified cubic-output branch over the golden field has exactly
two candidate unit classes. The class of the fundamental unit forces
both fifth-power inputs to be units modulo three, with product five
and sum zero modulo nine. In the identity class one input is zero
modulo nine. -/
theorem unramified_fifths_cube_dichotomy {x y z:ℤ} (cp:IsCoprime x y) (un:¬(5:ℤ)∣x+y) (eq:x^5+y^5=z^3) :
    ∃ (a:ℤ) (w:G), x+y=a^3 ∧
    (((⟨x^2+y^2,-x*y⟩:G)=w^3 ∧ (9:ℤ)∣x*y) ∨
     ((⟨x^2+y^2,-x*y⟩:G)=phiG*w^3 ∧ (9:ℤ)∣x*y-5 ∧ (9:ℤ)∣(x+y))) := by
  obtain ⟨a,w,lin,mark⟩ := raw_golden_cube cp un eq
  have cnt:=contact_nine cp lin
  have l1 : ∀ m n:ZMod 9, contact9 (coR 1 0 m n) (coI 1 0 m n) → coI 1 0 m n=0 := by decide +kernel
  have l2 : ∀ m n:ZMod 9, contact9 (coR 0 1 m n) (coI 0 1 m n) → coR 0 1 m n=8 ∧ coI 0 1 m n=4 := by decide +kernel
  have l3 : ∀ m n:ZMod 9, ¬contact9 (coR 1 1 m n) (coI 1 1 m n) := by decide +kernel
  refine ⟨a,w,lin,?_⟩
  rcases mark with h|h|h
  · have hm : gFactor x y=(1:G)*w^3 := by simpa using h
    obtain ⟨rr,ii⟩ := coefficient_lift hm
    change (x:ZMod 9)^2+y^2=coR (R:=ZMod 9) 1 0 w.re w.im at rr
    change -(x:ZMod 9)*y=coI (R:=ZMod 9) 1 0 w.re w.im at ii
    rw [rr,ii] at cnt
    have i := ii.trans (l1 _ _ cnt)
    exact Or.inl ⟨h,(ZMod.intCast_zmod_eq_zero_iff_dvd (x*y) 9).mp (by push_cast;linear_combination -i)⟩
  · obtain ⟨rr,ii⟩ := coefficient_lift h
    change (x:ZMod 9)^2+y^2=coR (R:=ZMod 9) 0 1 w.re w.im at rr
    change -(x:ZMod 9)*y=coI (R:=ZMod 9) 0 1 w.re w.im at ii
    rw [rr,ii] at cnt
    obtain ⟨cc,dd⟩:=l2 _ _ cnt
    have l := congrArg (fun n:ℤ=>(n:ZMod 9)) lin
    push_cast at l
    have nr : ((x:ZMod 9)+y)^2=0 := by
      have r:=rr.trans cc;have i:=ii.trans dd
      linear_combination r-2*i
    have a0 := (by decide : ∀ v:ZMod 9, (v^3)^2=0 → v^3=0) a (l ▸ nr)
    have pr : (x:ZMod 9)*y-5=0 := by
      have i:=ii.trans dd
      calc (x:ZMod 9)*y-5 = (-9:ZMod 9) := by linear_combination -i
           _ = 0 := by decide
    exact Or.inr ⟨h,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;exact pr),(ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;exact l.trans a0)⟩
  · obtain ⟨rr,ii⟩ := coefficient_lift h
    change (x:ZMod 9)^2+y^2=coR (R:=ZMod 9) 1 1 w.re w.im at rr
    change -(x:ZMod 9)*y=coI (R:=ZMod 9) 1 1 w.re w.im at ii
    exact (l3 _ _ (rr ▸ ii ▸ cnt)).elim

end BealLayers.Golden.CubeTransfer

namespace BealLayers.Golden.CubeTransfer

def ram5 : G := phiG+2

private theorem signed_cube {a b c:ℤ} (cp:IsCoprime a b) (eq:a*b=c^3) : ∃t:ℤ,a=t^3 := by
  have fac : a.natAbs*b.natAbs=c.natAbs^3 := by simpa only [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs eq
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr (Int.isCoprime_iff_nat_coprime.mp cp).gcd_eq_one) fac
  rcases Int.natAbs_eq_natAbs_iff.mp (show a.natAbs=((t:ℤ)^3).natAbs by simpa only [Int.natAbs_pow,Int.natAbs_natCast] using ht) with h|h
  · exact ⟨t,h⟩
  · exact ⟨-t,by rw [h];ring⟩

theorem ramified_raw_golden {x y z:ℤ} (cp:IsCoprime x y) (ram:(5:ℤ)∣x+y) (eq:x^5+y^5=z^3) :
    ∃(a:ℤ)(w:G),x+y=25*a^3 ∧
      ((⟨x^2+y^2,-x*y⟩:G)=ram5*w^3 ∨ (⟨x^2+y^2,-x*y⟩:G)=(ram5*phiG)*w^3 ∨
       (⟨x^2+y^2,-x*y⟩:G)=(ram5*phiG^2)*w^3) := by
  obtain ⟨k,hk⟩ := ram
  have xx : x=5*k-y := by omega
  let R := 125*k^4-125*k^3*y+50*k^2*y^2-10*k*y^3+y^4
  have fac : 25*k*R=z^3 := by dsimp [R];rw [xx] at eq;linear_combination eq
  have pk : IsCoprime k y := by obtain ⟨a,b,h⟩:=cp;rw [xx] at h;exact ⟨5*a,b-a,by linear_combination h⟩
  have py : IsCoprime (5:ℤ) y := by obtain ⟨a,b,h⟩:=cp;rw [xx] at h;exact ⟨k*a,b-a,by linear_combination h⟩
  have pr : IsCoprime (5:ℤ) R := by
    obtain ⟨a,b,h⟩:=py.pow_right (n:=4)
    exact ⟨a-b*(25*k^4-25*k^3*y+10*k^2*y^2-2*k*y^3),b,by dsimp [R];linear_combination h⟩
  have kr : IsCoprime k R := by
    obtain ⟨a,b,h⟩:=pk.pow_right (n:=4)
    exact ⟨a-b*(125*k^3-125*k^2*y+50*k*y^2-10*y^3),b,by dsimp [R];linear_combination h⟩
  obtain ⟨c,hc⟩ := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow (n:=3) (show (5:ℤ)∣z^3 from ⟨5*k*R,by linear_combination -fac⟩)
  rw [hc] at fac
  obtain ⟨l,hl⟩ := pr.dvd_of_dvd_mul_right (show (5:ℤ)∣k*R from ⟨c^3,by nlinarith only [fac]⟩)
  have lr := kr.of_isCoprime_of_dvd_left (show l∣k from ⟨5,by rw [hl];ring⟩)
  have ff : l*R=c^3 := by rw [hl] at fac; nlinarith only [fac]
  obtain ⟨a,ha⟩ := signed_cube lr ff
  obtain ⟨b,hb⟩ := signed_cube lr.symm ((mul_comm ..).trans ff)
  let β:G:=⟨15*k^2-5*k*y+y^2,-5*k^2⟩
  have norm : β.norm=R := by rw [golden_norm];dsimp [β,R];ring
  have mark : (⟨x^2+y^2,-x*y⟩:G)=ram5*β := by rw [xx];ext <;> simp [ram5,phiG,β,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
  have rel : IsRelPrime β (star β) := by
    have ci : IsCoprime (125*k^4) R := by convert (pr.pow_left (m:=3)).mul_left (kr.pow_left (m:=4)) using 1 <;> norm_num
    intro d da db
    have dn := dvd_pow (dvd_sub da db) (by decide : (2:ℕ)≠0)
    have dif : (β-star β)^2=((125*k^4:ℤ):G) := by change (β-star β)^2=(⟨125*k^4,0⟩:G);ext <;> simp [β,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    rw [dif] at dn
    have dr : d∣(R:G) := by
      have h := dvd_mul_of_dvd_left da (star β)
      rwa [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,norm,algebraMap_int_eq] at h
    exact (ci.map (Int.castRingHom G)).isRelPrime dn dr
  have prod : β*star β=(b:G)^3 := by rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,norm,hb,map_pow,algebraMap_int_eq];rfl
  let := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨v,e,he⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr rel) prod
  obtain ⟨s,j|j|j⟩:=golden_unit_cube_class e.isUnit
  all_goals refine ⟨a,v*s,by rw [hk,hl,ha];ring,?_⟩
  all_goals rw [mark,←he,j]
  · left;ring
  · right;left;ring
  · right;right;ring

end BealLayers.Golden.CubeTransfer

namespace BealLayers.Golden.CubeTransfer
private def ram_baseR {R:Type*} [CommRing R] (m n:R) := m^3+3*m*n^2+n^3
private def ram_baseI {R:Type*} [CommRing R] (m n:R) := 3*m^2*n+3*m*n^2+2*n^3
private def ram_coR {R:Type*} [CommRing R] (d e m n:R) := d*ram_baseR m n+e*ram_baseI m n
private def ram_coI {R:Type*} [CommRing R] (d e m n:R) := d*ram_baseI m n+e*ram_baseR m n+e*ram_baseI m n

private theorem ram_coefficient_lift (M:ℕ) {x y:ℤ} {d w:G} (mark:(⟨x^2+y^2,-x*y⟩:G)=d*w^3) :
    (x:ZMod M)^2+y^2=ram_coR (R:=ZMod M) d.re d.im w.re w.im ∧ -(x:ZMod M)*y=ram_coI (R:=ZMod M) d.re d.im w.re w.im := by
  have re := congrArg QuadraticAlgebra.re mark
  have im := congrArg QuadraticAlgebra.im mark
  simp only [pow_succ w,pow_zero,one_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at re im
  have rr := congrArg (fun i:ℤ=>(i:ZMod M)) re
  have ii := congrArg (fun i:ℤ=>(i:ZMod M)) im
  push_cast at rr ii
  constructor <;> dsimp [ram_coR,ram_coI,ram_baseI,ram_baseR]
  · linear_combination rr
  · linear_combination ii


private def good8 (A B:ZMod 8) := ¬(4*A=0 ∧ 4*B=0) ∧ (A-2*B=0 ∨ A-2*B=1) ∧ (A+2*B=0 ∨ A+2*B=1 ∨ A+2*B=4)
private instance (A B:ZMod 8):Decidable (good8 A B) := by unfold good8;infer_instance
private theorem lift8 {x y a:ℤ} (cp:IsCoprime x y) (h:x+y=25*a^3) :
    good8 ((x:ZMod 8)^2+y^2) (-(x:ZMod 8)*y) := by
  have pp : ¬(4*(x:ZMod 8)=0 ∧ 4*(y:ZMod 8)=0) := by
    have cv (v:ℤ) (h:4*(v:ZMod 8)=0) : (2:ℤ)∣v := by
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*v) 8).mp (by push_cast;exact h)
      exact ⟨k,by norm_num at hk;omega⟩
    exact fun h => (show ¬IsUnit (2:ℤ) by decide) (cp.isRelPrime (cv x h.1) (cv y h.2))
  have pr : ∀ x y:ZMod 8, ¬(4*x=0 ∧ 4*y=0) → ¬(4*(x^2+y^2)=0 ∧ 4*(-x*y)=0) := by decide
  have eff : ∀u:ZMod 8, (25*u^3)^2=0 ∨ (25*u^3)^2=1 := by decide
  have sc : ∀u:ZMod 8, u^2=0 ∨ u^2=1 ∨ u^2=4 := by decide
  have e:=congrArg (fun n:ℤ=>(n:ZMod 8)) h
  push_cast at e
  refine ⟨pr _ _ pp,?_,?_⟩
  · rw [show (x:ZMod 8)^2+y^2-2*(-x*y)=((x:ZMod 8)+y)^2 by ring,e];exact eff a
  · rw [show (x:ZMod 8)^2+y^2+2*(-x*y)=((x:ZMod 8)-y)^2 by ring];exact sc _

private theorem lift8mod {x y a:ℤ} (cp:IsCoprime x y) (e:(x:ZMod 8)+y=25*(a:ZMod 8)^3) :
    good8 ((x:ZMod 8)^2+y^2) (-(x:ZMod 8)*y) := by
  have pp : ¬(4*(x:ZMod 8)=0 ∧ 4*(y:ZMod 8)=0) := by
    have cv (v:ℤ) (h:4*(v:ZMod 8)=0) : (2:ℤ)∣v := by
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*v) 8).mp (by push_cast;exact h)
      exact ⟨k,by norm_num at hk;omega⟩
    exact fun h => (show ¬IsUnit (2:ℤ) by decide) (cp.isRelPrime (cv x h.1) (cv y h.2))
  have pr : ∀ x y:ZMod 8, ¬(4*x=0 ∧ 4*y=0) → ¬(4*(x^2+y^2)=0 ∧ 4*(-x*y)=0) := by decide
  have eff : ∀u:ZMod 8, (25*u^3)^2=0 ∨ (25*u^3)^2=1 := by decide
  have sc : ∀u:ZMod 8, u^2=0 ∨ u^2=1 ∨ u^2=4 := by decide
  refine ⟨pr _ _ pp,?_,?_⟩
  · rw [show (x:ZMod 8)^2+y^2-2*(-x*y)=((x:ZMod 8)+y)^2 by ring,e];exact eff a
  · rw [show (x:ZMod 8)^2+y^2+2*(-x*y)=((x:ZMod 8)-y)^2 by ring];exact sc _

private def good9 (A B:ZMod 9) := ¬(3*A=0 ∧ 3*B=0) ∧ (A-2*B=0 ∨ A-2*B=4) ∧ (A+2*B=0 ∨ A+2*B=1 ∨ A+2*B=4 ∨ A+2*B=7)
private instance (A B:ZMod 9):Decidable (good9 A B) := by unfold good9;infer_instance
private theorem lift9 {x y a:ℤ} (cp:IsCoprime x y) (h:x+y=25*a^3) :
    good9 ((x:ZMod 9)^2+y^2) (-(x:ZMod 9)*y) := by
  have pp : ¬(3*(x:ZMod 9)=0 ∧ 3*(y:ZMod 9)=0) := by
    have cv (v:ℤ) (h:3*(v:ZMod 9)=0) : (3:ℤ)∣v := by
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*v) 9).mp (by push_cast;exact h)
      exact ⟨k,by norm_num at hk;omega⟩
    exact fun h => (show ¬IsUnit (3:ℤ) by decide) (cp.isRelPrime (cv x h.1) (cv y h.2))
  have pr : ∀ x y:ZMod 9, ¬(3*x=0 ∧ 3*y=0) → ¬(3*(x^2+y^2)=0 ∧ 3*(-x*y)=0) := by decide
  have eff : ∀u:ZMod 9, (25*u^3)^2=0 ∨ (25*u^3)^2=4 := by decide
  have sc : ∀u:ZMod 9, u^2=0 ∨ u^2=1 ∨ u^2=4 ∨ u^2=7 := by decide
  have e:=congrArg (fun n:ℤ=>(n:ZMod 9)) h
  push_cast at e
  refine ⟨pr _ _ pp,?_,?_⟩
  · rw [show (x:ZMod 9)^2+y^2-2*(-x*y)=((x:ZMod 9)+y)^2 by ring,e];exact eff a
  · rw [show (x:ZMod 9)^2+y^2+2*(-x*y)=((x:ZMod 9)-y)^2 by ring];exact sc _

/-- If five divides the linear factor, the ramified real factor is
exactly (φ+2) times a cube, and 5400 divides x+y. -/
theorem ramified_fifths_cube_single_class {x y z:ℤ} (cp:IsCoprime x y) (ram:(5:ℤ)∣x+y) (eq:x^5+y^5=z^3) :
    ∃(a:ℤ)(w:G), x+y=5400*a^3 ∧ (⟨x^2+y^2,-x*y⟩:G)=ram5*w^3 ∧ (9:ℤ)∣x*y+1 := by
  obtain ⟨a,w,h,raw⟩ := ramified_raw_golden cp ram eq
  have c8:=lift8 cp h
  have c9:=lift9 cp h
  rcases raw with mark|mark|mark
  · obtain ⟨r8,i8⟩ := ram_coefficient_lift 8 mark
    change (x:ZMod 8)^2+y^2=ram_coR (R:=ZMod 8) 2 1 w.re w.im at r8
    change -(x:ZMod 8)*y=ram_coI (R:=ZMod 8) 2 1 w.re w.im at i8
    rw [r8,i8] at c8
    obtain ⟨r9,i9⟩ := ram_coefficient_lift 9 mark
    change (x:ZMod 9)^2+y^2=ram_coR (R:=ZMod 9) 2 1 w.re w.im at r9
    change -(x:ZMod 9)*y=ram_coI (R:=ZMod 9) 2 1 w.re w.im at i9
    rw [r9,i9] at c9
    have c1 : ∀m n:ZMod 8, good8 (ram_coR 2 1 m n) (ram_coI 2 1 m n) → 4*ram_coI 2 1 m n≠0 := by decide +kernel
    have c2 : ∀m n:ZMod 9, good9 (ram_coR 2 1 m n) (ram_coI 2 1 m n) → ram_coR 2 1 m n=2 ∧ ram_coI 2 1 m n=1 := by decide +kernel
    have i:=c1 _ _ c8
    rw [←i8] at i
    obtain ⟨re,im⟩ := c2 _ _ c9
    have A:=r9.trans re
    have B:=i9.trans im
    have L8:= congrArg (fun z:ℤ=>(z:ZMod 8)) h
    have L9:= congrArg (fun z:ℤ=>(z:ZMod 9)) h
    push_cast at L8 L9
    have a8 := (by decide : ∀x y a:ZMod 8, 4*(-x*y)≠0 → x+y=25*a^3 → 4*a=0) x y a i L8
    have e9 : ((x:ZMod 9)+y)^2=0 := by linear_combination A-2*B
    have a9 := (by decide : ∀a:ZMod 9,(25*a^3)^2=0 → 3*a=0) a (L9 ▸ e9)
    obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*a) 8).mp (by push_cast;exact a8)
    obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*a) 9).mp (by push_cast;exact a9)
    norm_num at hm hn
    have aa : a=6*(a/6) := by omega
    refine ⟨a/6,w,?_,mark,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;linear_combination -B)⟩
    rw [h];linear_combination 25*(a^2+6*a*(a/6)+36*(a/6)^2)*aa
  · obtain ⟨r8,i8⟩ := ram_coefficient_lift 8 mark
    change (x:ZMod 8)^2+y^2=ram_coR (R:=ZMod 8) 1 3 w.re w.im at r8
    change -(x:ZMod 8)*y=ram_coI (R:=ZMod 8) 1 3 w.re w.im at i8
    rw [r8,i8] at c8
    exact False.elim ((by decide +kernel : ∀m n:ZMod 8, ¬good8 (ram_coR 1 3 m n) (ram_coI 1 3 m n)) _ _ c8)
  · obtain ⟨r9,i9⟩ := ram_coefficient_lift 9 mark
    change (x:ZMod 9)^2+y^2=ram_coR (R:=ZMod 9) 3 4 w.re w.im at r9
    change -(x:ZMod 9)*y=ram_coI (R:=ZMod 9) 3 4 w.re w.im at i9
    rw [r9,i9] at c9
    exact False.elim ((by decide +kernel : ∀m n:ZMod 9, ¬good9 (ram_coR 3 4 m n) (ram_coI 3 4 m n)) _ _ c9)

theorem phi_cube_even_root {x y a:ℤ} {w:G} (cp:IsCoprime x y) (lin:x+y=a^3)
    (mark:(⟨x^2+y^2,-x*y⟩:G)=phiG*w^3) : (2:ℤ)∣a := by
  have e:=congrArg (fun n:ℤ=>(n:ZMod 8)) lin
  push_cast at e
  have p : (x:ZMod 8)+y=25*(a:ZMod 8)^3 := by rw [e,show (25:ZMod 8)=1 by decide,one_mul]
  have cnt:=lift8mod cp p
  obtain ⟨rr,ii⟩ := ram_coefficient_lift 8 mark
  change (x:ZMod 8)^2+y^2=ram_coR (R:=ZMod 8) 0 1 w.re w.im at rr
  change -(x:ZMod 8)*y=ram_coI (R:=ZMod 8) 0 1 w.re w.im at ii
  rw [rr,ii] at cnt
  have chk : ∀m n:ZMod 8, good8 (ram_coR 0 1 m n) (ram_coI 0 1 m n) → 4*ram_coI 0 1 m n≠0 := by decide +kernel
  have nz:=chk _ _ cnt
  rw [←ii] at nz
  have az := (by decide : ∀x y a:ZMod 8,4*(-x*y)≠0 → x+y=a^3 → 4*a=0) _ _ _ nz e
  obtain ⟨k,hk⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd (4*a) 8).mp (by push_cast;exact az)
  exact ⟨k,by norm_num at hk;omega⟩


end BealLayers.Golden.CubeTransfer

namespace BealLayers.Golden.CubeTransfer

theorem signed_fifths_cube_three_chambers {x y z:ℤ} (cp:IsCoprime x y) (eq:x^5+y^5=z^3) :
    ∃(a:ℤ)(w:G), let α:G:=⟨x^2+y^2,-x*y⟩
      (x+y=a^3 ∧ α=w^3 ∧ (9:ℤ)∣x*y ∧ ¬(5:ℤ)∣x+y) ∨
      (x+y=216*a^3 ∧ α=phiG*w^3 ∧ (9:ℤ)∣x*y-5 ∧ ¬(5:ℤ)∣x+y) ∨
      (x+y=5400*a^3 ∧ α=ram5*w^3 ∧ (9:ℤ)∣x*y+1) := by
  by_cases ram : (5:ℤ)∣x+y
  · obtain ⟨a,w,lin,mark,res⟩:=ramified_fifths_cube_single_class cp ram eq
    exact ⟨a,w,Or.inr (Or.inr ⟨lin,mark,res⟩)⟩
  obtain ⟨a,w,lin,f|f⟩ := unramified_fifths_cube_dichotomy cp ram eq
  · exact ⟨a,w,Or.inl ⟨lin,f.1,f.2,ram⟩⟩
  obtain ⟨mark,res,sum⟩:=f
  obtain ⟨b,hb⟩ := phi_cube_even_root cp lin mark
  obtain ⟨m,hm⟩ := sum
  obtain ⟨n,hn⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow (n:=3)
    (show (3:ℤ)∣a^3 from ⟨3*m,by linear_combination hm-lin⟩)
  have six : a=6*(a/6) := by omega
  exact ⟨a/6,w,Or.inr (Or.inl ⟨by rw [lin];linear_combination (a^2+6*a*(a/6)+36*(a/6)^2)*six,mark,res,ram⟩)⟩

end BealLayers.Golden.CubeTransfer

namespace BealLayers.Golden.CubeTransfer

private theorem deep_im {x y a:ℤ} {w:G} (cp:IsCoprime x y) (lin:x+y=5400*a^3)
    (mark:(⟨x^2+y^2,-x*y⟩:G)=ram5*w^3) (xy9:(9:ℤ)∣x*y+1) : (30375:ℤ)∣w.im := by
  let m:=w.re
  let n:=w.im
  let Q:=3*m^2+3*m*n+2*n^2
  have realpart:=congrArg QuadraticAlgebra.re mark
  have imagpart:=congrArg QuadraticAlgebra.im mark
  simp only [ram5,phiG,pow_succ w,pow_zero,one_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] at realpart imagpart
  have f : n*Q= -5832000*a^6 := by
    dsimp [m,n,Q]
    have s : (x+y)^2=29160000*a^6 := by rw [lin];ring
    nlinarith only [s,realpart,imagpart]
  have im : -x*y=m^3+3*m*n^2+n^3+3*(3*m^2*n+3*m*n^2+2*n^3) := by dsimp [m,n];linear_combination imagpart
  have g5 : ¬(5:ℤ)∣x*y := by
    intro d
    have e:= (show Prime (5:ℤ) by norm_num).dvd_mul.mp d
    have l : (5:ℤ)∣x+y := ⟨1080*a^3,by rw [lin];ring⟩
    apply (show ¬IsUnit (5:ℤ) by decide)
    rcases e with h|h
    · exact cp.isRelPrime h (by convert dvd_sub l h using 1;ring)
    · exact cp.isRelPrime (by convert dvd_sub l h using 1;ring) h
  have g3 : ¬(3:ℤ)∣x*y := by obtain ⟨u,hu⟩:=xy9;omega
  have divs (p:ℤ) (hi:¬p∣x*y) (hn:p∣n) : ¬p∣m := by
    rintro ⟨u,hu⟩
    obtain ⟨v,hv⟩:=hn
    apply hi
    refine ⟨-(p^2*u^3+3*p^2*u*v^2+p^2*v^3+3*(3*p^2*u^2*v+3*p^2*u*v^2+2*p^2*v^3)),?_⟩
    rw [hu,hv] at im
    linear_combination -im
  have mod25:=congrArg (fun v:ℤ=>(v:ZMod 25)) f
  dsimp [Q] at mod25;push_cast at mod25
  have n25 := (by decide +kernel : ∀m n:ZMod 25,n*(3*m^2+3*m*n+2*n^2)=0 → 5*n=0) m n
    (by rw [show (5832000:ZMod 25)=0 by decide] at mod25;simpa using mod25)
  obtain ⟨v,hv⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd (5*n) 25).mp (by push_cast;exact n25)
  have n5 : (5:ℤ)∣n := ⟨v,by norm_num at hv;omega⟩
  have mod3:=congrArg (fun v:ℤ=>(v:ZMod 3)) f
  dsimp [Q] at mod3;push_cast at mod3
  have n3 : (3:ℤ)∣n := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp
    ((by decide : ∀m n:ZMod 3,n*(3*m^2+3*m*n+2*n^2)=0 → n=0) m n
      (by rw [show (5832000:ZMod 3)=0 by decide] at mod3;simpa using mod3))
  have m5:=divs 5 g5 n5
  have m3:=divs 3 g3 n3
  have gcdp (p:ℕ) (pr:p.Prime) (g:ℤ) (nn:¬(p:ℤ)∣g) : IsCoprime (p:ℤ) g :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using pr.coprime_iff_not_dvd.mpr (fun d => nn (Int.natAbs_dvd_natAbs.mp (by simpa using d))))
  obtain ⟨k,hk⟩:=n3
  let C:=m^2+3*m*k+6*k^2
  have qc : Q=3*C := by dsimp [Q,C];rw [hk];ring
  have c3 : ¬(3:ℤ)∣C := by
    intro d
    apply m3
    apply (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow (n:=2)
    convert dvd_sub d (dvd_mul_right (3:ℤ) (m*k+2*k^2)) using 1
    dsimp [C];ring
  have q5 : ¬(5:ℤ)∣Q := by
    intro d
    obtain ⟨l,hl⟩:=n5
    have a : (5:ℤ)∣3*m^2 := by
      have ident : Q-5*(3*m*l+10*l^2)=3*m^2 := by
        change 3*m^2+3*m*n+2*n^2-5*(3*m*l+10*l^2)=3*m^2
        rw [hl];ring
      rw [←ident]
      exact dvd_sub d (dvd_mul_right (5:ℤ) (3*m*l+10*l^2))
    have mm:=((show Prime (5:ℤ) by norm_num).dvd_mul.mp a).resolve_left (by decide)
    exact m5 ((show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow mm)
  have d5 : (5:ℤ)^3∣n := ((gcdp 5 Nat.prime_five Q q5).pow_left (m:=3)).dvd_of_dvd_mul_right
    (show (5:ℤ)^3∣n*Q from ⟨-46656*a^6,by rw [f];ring⟩)
  have c : n*C= -1944000*a^6 := by rw [qc] at f;nlinarith only [f]
  have d3 : (3:ℤ)^5∣n := ((gcdp 3 Nat.prime_three C c3).pow_left (m:=5)).dvd_of_dvd_mul_right
    (show (3:ℤ)^5∣n*C from ⟨-8000*a^6,by rw [c];ring⟩)
  have cg : IsCoprime ((5:ℤ)^3) ((3:ℤ)^5) := ⟨35,-18,by norm_num⟩
  exact cg.mul_dvd d5 d3

/-- The unique ramified golden cube root is a scalar modulo 30375. -/
theorem ramified_fifths_deep_golden_root {x y z:ℤ} (cp:IsCoprime x y)
    (ram:(5:ℤ)∣x+y) (eq:x^5+y^5=z^3) :
    ∃ (a:ℤ) (w:G), x+y=5400*a^3 ∧
      (⟨x^2+y^2,-x*y⟩:G)=ram5*w^3 ∧ (9:ℤ)∣x*y+1 ∧ (30375:ℤ)∣w.im := by
  obtain ⟨a,w,l,m,r⟩ := ramified_fifths_cube_single_class cp ram eq
  exact ⟨a,w,l,m,r,deep_im cp l m r⟩

end BealLayers.Golden.CubeTransfer
