import Mathlib

namespace BealLayers.FourthPowerParameters

variable {n : ℕ}

private theorem split_three {P Q R c : ℕ} (pq : P.Coprime Q) (pr : P.Coprime R)
    (qr : Q.Coprime R) (eq : P*Q*R=c^n) :
    ∃ u v w : ℕ, P=u^n ∧ Q=v^n ∧ R=w^n := by
  have take {a b : ℕ} (co : a.Coprime b) (e : a*b=c^n) :
      ∃ z : ℕ, a=z^n := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) e
  obtain ⟨u,hu⟩ := take (pq.mul_right pr) (by simpa [mul_assoc] using eq)
  obtain ⟨v,hv⟩ := take (pq.symm.mul_right qr) (by simpa only [←mul_assoc,mul_comm Q P] using eq)
  obtain ⟨w,hw⟩ := take (pr.mul_left qr).symm ((mul_comm ..).trans eq)
  exact ⟨u,v,w,hu,hv,hw⟩

private theorem cop_square_sum {a b R n : ℕ} (co : a.Coprime b) (eq : a^2+b^2=n*R) :
    a.Coprime R := by
  by_contra hc
  obtain ⟨p,pp,pa,pr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have pb : p∣b^2 := (Nat.dvd_add_iff_right (dvd_pow pa (by decide : (2:ℕ)≠0))).mpr
    (eq ▸ dvd_mul_of_dvd_right pr n)
  exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pa (pp.dvd_of_dvd_pow pb)) co

private theorem roots_coprime (np:0 < n) {a b : ℕ} (h : (a^n).Coprime (b^n)) : a.Coprime b := by
  rwa [Nat.coprime_pow_left_iff np,Nat.coprime_pow_right_iff np] at h

private theorem odd_factor_of_odd {a b : ℕ} (h : a∣b) (hb : Odd b) : Odd a :=
  Nat.not_even_iff_odd.mp (fun bad => hb.not_two_dvd_nat ((even_iff_two_dvd.mp bad).trans h))

theorem odd_difference_parameters (hn:3≤n) {a b c : ℕ} (bp : 0<b) (lt : b<a) (co : a.Coprime b)
    (odd : Odd c) (eq : b^4+c^n=a^4) :
    ∃ P Q R : ℕ, 0<P ∧ 0<Q ∧ 0<R ∧ P.Coprime Q ∧ P≠Q ∧ P^(n*2)+Q^(n*2)=2*R^n := by
  let h := a-b
  let k := a+b
  let F := a^2+b^2
  have bh : a=b+h := by dsimp [h]; omega
  have hp : 0<h := Nat.sub_pos_of_lt lt
  have kp : 0<k := by dsimp [k]; omega
  have fp : 0<F := by dsimp [F]; positivity
  have prod : h*k*F=c^n := by dsimp [k,F]; rw [bh] at eq ⊢; nlinarith only [eq]
  have oh := odd_factor_of_odd (prod ▸ ((dvd_mul_right h k).trans (dvd_mul_right _ F))) (odd.pow (n:=n))
  have hk : h.Coprime k := by
    by_contra H
    obtain ⟨p,pp,ph,pk⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    have p2 : ¬p∣2 := by
      intro v
      have pe := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp v
      exact oh.not_two_dvd_nat (pe ▸ ph)
    have rel : h+2*b=k := by dsimp [k]; omega
    have pb := (pp.dvd_mul.mp ((Nat.dvd_add_iff_right ph).mpr (rel ▸ pk))).resolve_left p2
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt (bh ▸ dvd_add pb ph) pb) co
  have sq : h^2+k^2=2*F := by dsimp [k,F]; rw [bh]; ring
  obtain ⟨P,Q,R,eP,eQ,eR⟩ := split_three hk (cop_square_sum hk sq)
    (cop_square_sum hk.symm ((add_comm ..).trans sq)) prod
  have pos {z w : ℕ} (hw : 0<w) (e : w=z^n) : 0<z := by
    by_contra! nz; simp [Nat.eq_zero_of_le_zero nz,show n≠0 by omega] at e; omega
  exact ⟨P,Q,R,pos hp eP,pos kp eQ,pos fp eR,
    roots_coprime (n:=n) (by omega) (by rwa [←eP,←eQ]),fun hq => by rw [hq,←eQ] at eP; dsimp [k] at eP; omega,
    by rw [eP,eQ,eR] at sq; simpa [←pow_mul] using sq⟩

private theorem orient_even (hn:3≤n) {h k c : ℕ} (hp : 0<h) (kp : 0<k) (co : h.Coprime k)
    (ho : Odd h) (ke : Even k) (eq : 8*(h*k*(h^2+k^2))=c^n) :
    ∃ U V W : ℕ, 0<U ∧ 0<V ∧ 0<W ∧ U.Coprime V ∧ W.Coprime U ∧ W^n=U^(n*2)+(2^(n-3))^2*V^(n*2) := by
  let f := h^2+k^2
  have fo : Odd f := (ho.pow (n:=2)).add_even (ke.pow_of_ne_zero (by decide : (2:ℕ)≠0))
  have cf := cop_square_sum co (R:=f) (n:=1) (by simp [f])
  have kf := cop_square_sum co.symm (R:=f) (n:=1) (by simp [f,add_comm])
  have eight {x : ℕ} (odd : Odd x) : (8:ℕ).Coprime x :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).pow_left 3
  obtain ⟨U,T,W,eU,eT,eW⟩ := split_three (co.mul_right (eight ho).symm) cf (kf.mul_left (eight fo))
    (show h*(k*8)*f=c^n by dsimp [f]; convert eq using 1; ring)
  have te := Nat.prime_two.dvd_of_dvd_pow (show 2∣T^n by rw [←eT]; exact dvd_mul_of_dvd_right (by decide : 2∣8) _)
  obtain ⟨V,hV⟩ := te
  have e8 : (2:ℕ)^n=8*2^(n-3) := by
    conv_lhs => rw [show n=3+(n-3) by omega,pow_add]
    norm_num
  have ek : k=2^(n-3)*V^n := by
    rw [hV,mul_pow,e8] at eT
    nlinarith only [eT]
  have uv : U.Coprime V := by
    have cv := (co.coprime_dvd_right (show V^n∣k from ek ▸ dvd_mul_left _ _))
    exact roots_coprime (n:=n) (by omega) (eU ▸ cv)
  have wu : W.Coprime U := roots_coprime (n:=n) (by omega) (by rw [←eW,←eU]; exact cf.symm)
  have wf : W^n=U^(n*2)+(2^(n-3))^2*V^(n*2) := by rw [←eW]; dsimp [f]; rw [eU,ek]; simp only [pow_mul,mul_pow]
  refine ⟨U,V,W,?_,?_,?_,uv,wu,wf⟩
  · by_contra! z; simp [Nat.eq_zero_of_le_zero z,show n≠0 by omega] at eU; omega
  · by_contra! z; simp [Nat.eq_zero_of_le_zero z,show n≠0 by omega] at ek; omega
  · have positive : 0<f := by dsimp [f]; positivity
    by_contra! z; simp [Nat.eq_zero_of_le_zero z,show n≠0 by omega] at eW; omega

theorem even_difference_parameters (hn:3≤n) {a b c : ℕ} (bp : 0<b) (lt : b<a) (co : a.Coprime b)
    (even : Even c) (eq : b^4+c^n=a^4) :
    ∃ U V W : ℕ, 0<U ∧ 0<V ∧ 0<W ∧ U.Coprime V ∧ W.Coprime U ∧ W^n=U^(n*2)+(2^(n-3))^2*V^(n*2) := by
  have pair : Odd a ∧ Odd b := by
    have e := congrArg (fun z:ℕ => (z:ZMod 2)) eq
    push_cast at e
    have c0 := (ZMod.natCast_eq_zero_iff c 2).mpr (even_iff_two_dvd.mp even)
    have same : (a:ZMod 2)=(b:ZMod 2) := (by decide : ∀ a b c:ZMod 2, c=0 → b^4+c^3=a^4 → a=b) _ _ _ c0 (by simpa [c0,show n≠0 by omega] using e)
    have n2 : ¬2∣a := by
      intro h
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) h ((ZMod.natCast_eq_zero_iff b 2).mp
        (same.symm.trans ((ZMod.natCast_eq_zero_iff a 2).mpr h)))) co
    refine ⟨Nat.not_even_iff_odd.mp (fun e => n2 (even_iff_two_dvd.mp e)),Nat.not_even_iff_odd.mp ?_⟩
    intro eb
    exact n2 ((ZMod.natCast_eq_zero_iff a 2).mp
      (same.trans ((ZMod.natCast_eq_zero_iff b 2).mpr (even_iff_two_dvd.mp eb))))
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := pair
  let h := (a-b)/2
  let k := (a+b)/2
  have bh : b+h=k := by dsimp [h,k]; omega
  have ak : a=h+k := by dsimp [h,k]; omega
  have hp : 0<h := by dsimp [h]; omega
  have kp : 0<k := by omega
  have cp : h.Coprime k := by
    by_contra H
    obtain ⟨p,pp,p1,p2⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    have pb := (Nat.dvd_add_left p1).mp (bh ▸ p2)
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt (ak ▸ dvd_add p1 p2) pb) co
  have prod : 8*(h*k*(h^2+k^2))=c^n := by
    rw [ak,←bh] at eq
    rw [←bh]; nlinarith only [eq]
  rcases Nat.even_or_odd h with he|ho
  · apply orient_even hn kp hp cp.symm (Nat.not_even_iff_odd.mp (by rintro ⟨u,hu⟩; obtain ⟨v,hv⟩ := he; omega)) he
    convert prod using 1; ring
  · exact orient_even hn hp kp cp ho (Nat.not_odd_iff_even.mp (by rintro ⟨u,hu⟩; obtain ⟨v,hv⟩ := ho; omega)) prod

end BealLayers.FourthPowerParameters

namespace BealLayers.SepticDescent

/-- Integral normal basis formed by the three conjugates of ζ₇+ζ₇⁻¹. -/
@[ext] structure O where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def mulCoord {R : Type*} [CommRing R] (a b c A B C : R) :=
  -2*a*A-2*b*B-c*C+a*B+b*A+b*C+c*B

def normForm {R : Type*} [CommRing R] (a b c : R) : R :=
  a^3+b^3+c^3+3*(a^2*b+b^2*c+c^2*a)-4*(a^2*c+b^2*a+c^2*b)-a*b*c

namespace O

instance : Zero O := ⟨⟨0,0,0⟩⟩
instance : One O := ⟨⟨-1,-1,-1⟩⟩
instance : Add O := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩
instance : Neg O := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩
instance : Mul O := ⟨fun x y =>
  ⟨mulCoord x.a x.b x.c y.a y.b y.c,mulCoord x.b x.c x.a y.b y.c y.a,
   mulCoord x.c x.a x.b y.c y.a y.b⟩⟩

@[simp] theorem a_zero : (0:O).a=0 := rfl
@[simp] theorem b_zero : (0:O).b=0 := rfl
@[simp] theorem c_zero : (0:O).c=0 := rfl
@[simp] theorem a_one : (1:O).a= -1 := rfl
@[simp] theorem b_one : (1:O).b= -1 := rfl
@[simp] theorem c_one : (1:O).c= -1 := rfl
@[simp] theorem a_add (x y : O) : (x+y).a=x.a+y.a := rfl
@[simp] theorem b_add (x y : O) : (x+y).b=x.b+y.b := rfl
@[simp] theorem c_add (x y : O) : (x+y).c=x.c+y.c := rfl
@[simp] theorem a_neg (x : O) : (-x).a= -x.a := rfl
@[simp] theorem b_neg (x : O) : (-x).b= -x.b := rfl
@[simp] theorem c_neg (x : O) : (-x).c= -x.c := rfl
@[simp] theorem a_mul (x y : O) : (x*y).a=mulCoord x.a x.b x.c y.a y.b y.c := rfl
@[simp] theorem b_mul (x y : O) : (x*y).b=mulCoord x.b x.c x.a y.b y.c y.a := rfl
@[simp] theorem c_mul (x y : O) : (x*y).c=mulCoord x.c x.a x.b y.c y.a y.b := rfl

instance addG : AddCommGroup O := by
  refine { sub := fun x y => x + -y
           nsmul := @nsmulRec O ⟨0⟩ ⟨(·+·)⟩
           zsmul := @zsmulRec O ⟨0⟩ ⟨(·+·)⟩ ⟨Neg.neg⟩ (@nsmulRec O ⟨0⟩ ⟨(·+·)⟩)
           add_assoc := ?_, zero_add := ?_, add_zero := ?_, neg_add_cancel := ?_, add_comm := ?_ }
  all_goals intros; ext <;> simp [add_comm,add_left_comm]

@[simp] theorem a_sub (x y : O) : (x-y).a=x.a-y.a := rfl
@[simp] theorem b_sub (x y : O) : (x-y).b=x.b-y.b := rfl
@[simp] theorem c_sub (x y : O) : (x-y).c=x.c-y.c := rfl

def scalar (n : ℤ) : O := ⟨-n,-n,-n⟩

instance addOne : AddGroupWithOne O :=
  { addG with natCast := fun n => scalar n
              intCast := scalar
              natCast_zero := by ext <;> simp [scalar]
              natCast_succ := by intro n; ext <;> simp [scalar] <;> ring
              intCast_ofNat := fun _ => rfl
              intCast_negSucc := by intro n; ext <;> change -(Int.negSucc n) = -(-((n+1:ℕ):ℤ)) <;> omega }

instance : CommRing O := by
  refine { addOne with
           npow := @npowRec O ⟨1⟩ ⟨(·*·)⟩
           add_comm := ?_, left_distrib := ?_, right_distrib := ?_, zero_mul := ?_, mul_zero := ?_,
           mul_assoc := ?_, one_mul := ?_, mul_one := ?_, mul_comm := ?_ }
  all_goals intros; ext <;> simp [mulCoord] <;> ring

@[simp] theorem a_cast (n : ℤ) : (n:O).a= -n := rfl
@[simp] theorem b_cast (n : ℤ) : (n:O).b= -n := rfl
@[simp] theorem c_cast (n : ℤ) : (n:O).c= -n := rfl
@[simp] theorem a_natCast (n : ℕ) : (n:O).a= -(n:ℤ) := rfl
@[simp] theorem b_natCast (n : ℕ) : (n:O).b= -(n:ℤ) := rfl
@[simp] theorem c_natCast (n : ℕ) : (n:O).c= -(n:ℤ) := rfl
@[simp] theorem a_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n):O).a= -(ofNat(n):ℤ) := rfl
@[simp] theorem b_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n):O).b= -(ofNat(n):ℤ) := rfl
@[simp] theorem c_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n):O).c= -(ofNat(n):ℤ) := rfl
instance : CharZero O where
  cast_injective _ _ h := by simpa using congrArg O.a h
instance : Nontrivial O := ⟨0,1,by intro h; simpa using congrArg O.a h⟩

def sigma : O →+* O where
  toFun x := ⟨x.c,x.a,x.b⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def N (x : O) : ℤ := normForm x.a x.b x.c
def H (x : O) : ℕ := x.a.natAbs+x.b.natAbs+x.c.natAbs

theorem norm_product (x : O) : x*sigma x*sigma (sigma x) = (N x:O) := by
  ext <;> simp only [a_mul,b_mul,c_mul,a_cast,b_cast,c_cast] <;> dsimp [sigma,N,normForm,mulCoord] <;> ring

@[simp] theorem norm_multiply (x y : O) : N (x*y)=N x*N y := by
  apply Int.cast_injective (α:=O)
  push_cast
  rw [←norm_product,←norm_product,←norm_product]
  simp only [map_mul]
  ring

@[simp] theorem norm_scalar (n : ℤ) : N (n:O)=n^3 := by simp [N,normForm]; ring
@[simp] theorem norm_sigma (x : O) : N (sigma x)=N x := by simp [N,sigma,normForm]; ring

private theorem norm_nonzero_aux (n : ℕ) (x : O) (hn : H x=n) (eqn : N x=0) : x=0 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hz : n=0
    · ext <;> simp [H] at hn ⊢ <;> omega
    obtain ⟨a,b,c⟩ := x
    have ee := congrArg (fun z:ℤ => (z:ZMod 2)) eqn
    dsimp [N,normForm] at ee; push_cast at ee
    have rr := (by decide : ∀ a b c : ZMod 2, normForm a b c=0 → a=0 ∧ b=0 ∧ c=0) _ _ _ ee
    obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp rr.1
    obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp rr.2.1
    obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp rr.2.2
    change a=2*r at hr
    change b=2*s at hs
    change c=2*t at ht
    subst a b c
    let w : O := ⟨r,s,t⟩
    have scale : (⟨2*r,2*s,2*t⟩:O)=2*w := by ext <;> simp [w,mulCoord] <;> ring
    have ns : 2*H w=n := by simpa [H,w,Int.natAbs_mul,Nat.mul_add] using hn
    have zw : N w=0 := by
      rw [scale,norm_multiply] at eqn
      have h2 : N 2=8 := by decide
      rw [h2] at eqn
      omega
    have small := ih (H w) (by omega) w rfl zw
    rw [scale,small,mul_zero]

theorem N_ne {x : O} (hx : x≠0) : N x≠0 := fun z => hx (norm_nonzero_aux _ _ rfl z)

theorem e_nonzero {x : O} (hx : x≠0) : x*sigma x*sigma (sigma x)≠0 := by
  rw [norm_product]; exact_mod_cast N_ne hx

end O
end BealLayers.SepticDescent

namespace BealLayers.SepticDescent

/-! The determinant has absolute value at most seven on the six faces
of the unit cube. Each quadrant certificate below is its polynomial
in the nonnegative barycentric coordinates b, a-b, c, a-c. -/

private theorem face00 (a b c : ℤ) (ha : 0<a)
    (bl : 0≤b) (bh : b≤a) (cl : 0≤c) (ch : c≤a) :
    |normForm a b c|≤7*a^3 := by
  have b0 : 0≤a-b := by omega
  have c0 : 0≤a-c := by omega
  have pa : 0<a^3 := pow_pos ha _
  apply abs_le.mpr
  constructor
  · have cert : 0≤(7*a^3+normForm a b c)*a^3 := by
      calc 0 ≤ 8*(a-b)^3*(a-c)^3 + 20*(a-b)^3*c*(a-c)^2 + 19*(a-b)^3*c^2*(a-c) + 8*(a-b)^3*c^3 + 27*b*(a-b)^2*(a-c)^3 + 68*b*(a-b)^2*c*(a-c)^2 + 60*b*(a-b)^2*c^2*(a-c) + 22*b*(a-b)^2*c^3 + 26*b^2*(a-b)*(a-c)^3 + 67*b^2*(a-b)*c*(a-c)^2 + 57*b^2*(a-b)*c^2*(a-c) + 19*b^2*(a-b)*c^3 + 8*b^3*(a-c)^3 + 22*b^3*c*(a-c)^2 + 19*b^3*c^2*(a-c) + 6*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]
  · have cert : 0≤(7*a^3-normForm a b c)*a^3 := by
      calc 0 ≤ 6*(a-b)^3*(a-c)^3 + 22*(a-b)^3*c*(a-c)^2 + 23*(a-b)^3*c^2*(a-c) + 6*(a-b)^3*c^3 + 15*b*(a-b)^2*(a-c)^3 + 58*b*(a-b)^2*c*(a-c)^2 + 66*b*(a-b)^2*c^2*(a-c) + 20*b*(a-b)^2*c^3 + 16*b^2*(a-b)*(a-c)^3 + 59*b^2*(a-b)*c*(a-c)^2 + 69*b^2*(a-b)*c^2*(a-c) + 23*b^2*(a-b)*c^3 + 6*b^3*(a-c)^3 + 20*b^3*c*(a-c)^2 + 23*b^3*c^2*(a-c) + 8*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]

private theorem face01 (a b c : ℤ) (ha : 0<a)
    (bl : 0≤b) (bh : b≤a) (cl : 0≤c) (ch : c≤a) :
    |normForm a b (-c)|≤7*a^3 := by
  have b0 : 0≤a-b := by omega
  have c0 : 0≤a-c := by omega
  have pa : 0<a^3 := pow_pos ha _
  apply abs_le.mpr
  constructor
  · have cert : 0≤(7*a^3+normForm a b (-c))*a^3 := by
      calc 0 ≤ 8*(a-b)^3*(a-c)^3 + 28*(a-b)^3*c*(a-c)^2 + 35*(a-b)^3*c^2*(a-c) + 14*(a-b)^3*c^3 + 27*b*(a-b)^2*(a-c)^3 + 94*b*(a-b)^2*c*(a-c)^2 + 112*b*(a-b)^2*c^2*(a-c) + 42*b*(a-b)^2*c^3 + 26*b^2*(a-b)*(a-c)^3 + 89*b^2*(a-b)*c*(a-c)^2 + 101*b^2*(a-b)*c^2*(a-c) + 35*b^2*(a-b)*c^3 + 8*b^3*(a-c)^3 + 26*b^3*c*(a-c)^2 + 27*b^3*c^2*(a-c) + 8*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]
  · have cert : 0≤(7*a^3-normForm a b (-c))*a^3 := by
      calc 0 ≤ 6*(a-b)^3*(a-c)^3 + 14*(a-b)^3*c*(a-c)^2 + 7*(a-b)^3*c^2*(a-c) + 15*b*(a-b)^2*(a-c)^3 + 32*b*(a-b)^2*c*(a-c)^2 + 14*b*(a-b)^2*c^2*(a-c) + 16*b^2*(a-b)*(a-c)^3 + 37*b^2*(a-b)*c*(a-c)^2 + 25*b^2*(a-b)*c^2*(a-c) + 7*b^2*(a-b)*c^3 + 6*b^3*(a-c)^3 + 16*b^3*c*(a-c)^2 + 15*b^3*c^2*(a-c) + 6*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]

private theorem face10 (a b c : ℤ) (ha : 0<a)
    (bl : 0≤b) (bh : b≤a) (cl : 0≤c) (ch : c≤a) :
    |normForm a (-b) c|≤7*a^3 := by
  have b0 : 0≤a-b := by omega
  have c0 : 0≤a-c := by omega
  have pa : 0<a^3 := pow_pos ha _
  apply abs_le.mpr
  constructor
  · have cert : 0≤(7*a^3+normForm a (-b) c)*a^3 := by
      calc 0 ≤ 8*(a-b)^3*(a-c)^3 + 20*(a-b)^3*c*(a-c)^2 + 19*(a-b)^3*c^2*(a-c) + 8*(a-b)^3*c^3 + 21*b*(a-b)^2*(a-c)^3 + 52*b*(a-b)^2*c*(a-c)^2 + 54*b*(a-b)^2*c^2*(a-c) + 26*b*(a-b)^2*c^3 + 14*b^2*(a-b)*(a-c)^3 + 35*b^2*(a-b)*c*(a-c)^2 + 45*b^2*(a-b)*c^2*(a-c) + 27*b^2*(a-b)*c^3 + 7*b^3*c^2*(a-c) + 8*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]
  · have cert : 0≤(7*a^3-normForm a (-b) c)*a^3 := by
      calc 0 ≤ 6*(a-b)^3*(a-c)^3 + 22*(a-b)^3*c*(a-c)^2 + 23*(a-b)^3*c^2*(a-c) + 6*(a-b)^3*c^3 + 21*b*(a-b)^2*(a-c)^3 + 74*b*(a-b)^2*c*(a-c)^2 + 72*b*(a-b)^2*c^2*(a-c) + 16*b*(a-b)^2*c^3 + 28*b^2*(a-b)*(a-c)^3 + 91*b^2*(a-b)*c*(a-c)^2 + 81*b^2*(a-b)*c^2*(a-c) + 15*b^2*(a-b)*c^3 + 14*b^3*(a-c)^3 + 42*b^3*c*(a-c)^2 + 35*b^3*c^2*(a-c) + 6*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]

private theorem face11 (a b c : ℤ) (ha : 0<a)
    (bl : 0≤b) (bh : b≤a) (cl : 0≤c) (ch : c≤a) :
    |normForm a (-b) (-c)|≤7*a^3 := by
  have b0 : 0≤a-b := by omega
  have c0 : 0≤a-c := by omega
  have pa : 0<a^3 := pow_pos ha _
  apply abs_le.mpr
  constructor
  · have cert : 0≤(7*a^3+normForm a (-b) (-c))*a^3 := by
      calc 0 ≤ 8*(a-b)^3*(a-c)^3 + 28*(a-b)^3*c*(a-c)^2 + 35*(a-b)^3*c^2*(a-c) + 14*(a-b)^3*c^3 + 21*b*(a-b)^2*(a-c)^3 + 74*b*(a-b)^2*c*(a-c)^2 + 98*b*(a-b)^2*c^2*(a-c) + 42*b*(a-b)^2*c^3 + 14*b^2*(a-b)*(a-c)^3 + 49*b^2*(a-b)*c*(a-c)^2 + 73*b^2*(a-b)*c^2*(a-c) + 35*b^2*(a-b)*c^3 + 7*b^3*c^2*(a-c) + 6*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]
  · have cert : 0≤(7*a^3-normForm a (-b) (-c))*a^3 := by
      calc 0 ≤ 6*(a-b)^3*(a-c)^3 + 14*(a-b)^3*c*(a-c)^2 + 7*(a-b)^3*c^2*(a-c) + 21*b*(a-b)^2*(a-c)^3 + 52*b*(a-b)^2*c*(a-c)^2 + 28*b*(a-b)^2*c^2*(a-c) + 28*b^2*(a-b)*(a-c)^3 + 77*b^2*(a-b)*c*(a-c)^2 + 53*b^2*(a-b)*c^2*(a-c) + 7*b^2*(a-b)*c^3 + 14*b^3*(a-c)^3 + 42*b^3*c*(a-c)^2 + 35*b^3*c^2*(a-c) + 8*b^3*c^3 := by positivity
           _ = _ := by dsimp [normForm]; ring
    have pos := nonneg_of_mul_nonneg_left cert pa
    linarith only [pos]

private theorem face_positive {a b c : ℤ} (ha : 0<a) (hb : |b|≤a) (hc : |c|≤a) :
    |normForm a b c|≤7*a^3 := by
  obtain ⟨bl,bh⟩ := abs_le.mp hb
  obtain ⟨cl,ch⟩ := abs_le.mp hc
  rcases le_total 0 b with bp|bn <;> rcases le_total 0 c with cp|cn
  · exact face00 _ _ _ ha bp bh cp ch
  · simpa using face01 a b (-c) ha bp bh (by omega) (by omega)
  · simpa using face10 a (-b) c ha (by omega) (by omega) cp ch
  · simpa using face11 a (-b) (-c) ha (by omega) (by omega) (by omega) (by omega)

private theorem face {a b c : ℤ} (hb : |b|≤|a|) (hc : |c|≤|a|) :
    |normForm a b c|≤7*|a|^3 := by
  rcases lt_trichotomy a 0 with neg|zero|pos
  · rw [abs_of_neg neg] at hb hc ⊢
    have e := face_positive (a:= -a) (b:= -b) (c:= -c) (by omega) (by simpa) (by simpa)
    rwa [show normForm (-a) (-b) (-c)= -normForm a b c by dsimp [normForm]; ring,abs_neg] at e
  · subst a; simp at hb hc; simp [hb,hc,normForm]
  · rw [abs_of_pos pos] at hb hc ⊢; exact face_positive pos hb hc

theorem norm_round_bound {a b c M : ℤ} (pos : 0<M)
    (ab : 2*|a|≤M) (bb : 2*|b|≤M) (cb : 2*|c|≤M) : |normForm a b c|<M^3 := by
  have lift {n z : ℤ} (h : |z|≤7*n^3) (p : 0≤n) (b : 2*n≤M) : |z|<M^3 := by
    have le := pow_le_pow_left₀ (by positivity : 0≤2*n) b 3
    by_cases hn : n=0
    · subst n
      have zz : z=0 := abs_nonpos_iff.mp (by simpa using h)
      rw [zz,abs_zero]; exact pow_pos pos _
    · nlinarith only [h,le,pow_pos (show 0<n by omega) 3]
  rcases le_total |a| |b| with ab'|ba'
  · rcases le_total |b| |c| with bc|cb'
    · rw [show normForm a b c=normForm c a b by dsimp [normForm]; ring]
      exact lift (face (ab'.trans bc) bc) (abs_nonneg _) cb
    · rw [show normForm a b c=normForm b c a by dsimp [normForm]; ring]
      exact lift (face cb' ab') (abs_nonneg _) bb
  · rcases le_total |a| |c| with ac|ca
    · rw [show normForm a b c=normForm c a b by dsimp [normForm]; ring]
      exact lift (face ac (ba'.trans ac)) (abs_nonneg _) cb
    · exact lift (face ba' ca) (abs_nonneg _) ab

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent
namespace O

private def rounded (a d : ℤ) : ℤ := round ((a:ℚ)/d)

private theorem wobble (a d : ℤ) (dn : d≠0) : 2*|a-d*rounded a d|≤|d| := by
  have dq : (d:ℚ)≠0 := by exact_mod_cast dn
  have h := abs_sub_round ((a:ℚ)/d)
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (d:ℚ))
  rw [←abs_mul,mul_sub,mul_div_cancel₀ _ dq] at hh
  have goal : (2:ℚ)*|(a:ℚ)-(d:ℚ)*round ((a:ℚ)/d)|≤|(d:ℚ)| := by linarith only [hh]
  unfold rounded
  exact_mod_cast goal

private def conjProd (x : O) := sigma x*sigma (sigma x)
private def quotient (x y : O) : O :=
  let z := x*conjProd y
  ⟨rounded z.a (N y),rounded z.b (N y),rounded z.c (N y)⟩
private def remainder (x y : O) := x-y*quotient x y

private theorem scalar_mul (n : ℤ) (u : O) : (n:O)*u=⟨n*u.a,n*u.b,n*u.c⟩ := by
  ext <;> simp [mulCoord] <;> ring

private theorem rem_small (x y : O) (hy : y≠0) : (N (remainder x y)).natAbs < (N y).natAbs := by
  let z := x*conjProd y
  let D := N y
  let q := quotient x y
  have dn : D≠0 := N_ne hy
  have factor : remainder x y*conjProd y=z-(D:O)*q := by
    change (x-y*q)*conjProd y=x*conjProd y-((N y:ℤ):O)*q
    rw [←norm_product]
    dsimp [conjProd]; ring
  have ncp : N (conjProd y)=D^2 := by simp [conjProd,D,pow_two]
  have np : N (remainder x y)*D^2=normForm (z.a-D*q.a) (z.b-D*q.b) (z.c-D*q.c) := by
    rw [←ncp,←norm_multiply,factor,scalar_mul]
    rfl
  have bound := norm_round_bound (abs_pos.mpr dn)
    (wobble z.a D dn) (wobble z.b D dn) (wobble z.c D dn)
  change |normForm (z.a-D*q.a) (z.b-D*q.b) (z.c-D*q.c)| < |D|^3 at bound
  rw [←np,abs_mul,abs_pow,show (3:ℕ)=1+2 from rfl,pow_add,pow_one] at bound
  have strict := lt_of_mul_lt_mul_right bound (sq_nonneg |D|)
  exact_mod_cast (show ((N (remainder x y)).natAbs:ℤ)<((N y).natAbs:ℤ) by simpa [Int.natCast_natAbs] using strict)

instance euclidean : EuclideanDomain O :=
  { (inferInstance : CommRing O), (inferInstance : Nontrivial O) with
    quotient := quotient
    quotient_zero := by intro x; ext <;> simp [quotient,rounded,N,normForm]
    remainder := remainder
    quotient_mul_add_remainder_eq := by intro x y; dsimp [remainder]; ring
    r := fun x y => (N x).natAbs < (N y).natAbs
    r_wellFounded := (measure (fun x : O => (N x).natAbs)).wf
    remainder_lt := rem_small
    mul_left_not_lt := by
      intro x y hy
      change ¬(N (x*y)).natAbs < (N x).natAbs
      rw [norm_multiply,Int.natAbs_mul]
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (N_ne hy))) }

theorem norm_of_unit {u : O} (hu : IsUnit u) : (N u).natAbs=1 := by
  obtain ⟨v,rfl⟩ := hu
  have ee := congrArg (fun x:O => (N x).natAbs) v.mul_inv
  rw [norm_multiply,Int.natAbs_mul] at ee
  have one : (N 1).natAbs=1 := by decide
  rw [one] at ee
  exact Nat.eq_one_of_dvd_one ⟨_, ee.symm⟩

end O
end BealLayers.SepticDescent

namespace BealLayers.SepticDescent
namespace UnitReduction

structure Frame where
  r : ℝ
  s : ℝ
  t : ℝ
  sum : r+s+t= -1
  rr : r^2= -2*r-s-2*t
  ss : s^2= -2*s-t-2*r
  tt : t^2= -2*t-r-2*s
  rs : r*s=r+t
  st : s*t=s+r
  tr : t*r=t+s

noncomputable def Frame.cycle (f : Frame) : Frame where
  r := f.s
  s := f.t
  t := f.r
  sum := by linarith [f.sum]
  rr := f.ss
  ss := f.tt
  tt := f.rr
  rs := f.st
  st := f.tr
  tr := f.rs

noncomputable def Frame.ev (f : Frame) : O →+* ℝ where
  toFun x := x.a*f.r+x.b*f.s+x.c*f.t
  map_zero' := by simp
  map_one' := by simp; linarith [f.sum]
  map_add' := by intro x y; simp; ring
  map_mul' := by
    intro x y
    simp only [O.a_mul,O.b_mul,O.c_mul,mulCoord]
    push_cast
    linear_combination -(x.a*y.a:ℝ)*f.rr-(x.b*y.b:ℝ)*f.ss-(x.c*y.c:ℝ)*f.tt
      -(x.a*y.b+x.b*y.a:ℝ)*f.rs-(x.b*y.c+x.c*y.b:ℝ)*f.st-(x.c*y.a+x.a*y.c:ℝ)*f.tr

private theorem root_exists : ∃ v:ℝ, v∈Set.Icc (31/25:ℝ) (5/4) ∧ v^3+v^2-2*v-1=0 := by
  exact intermediate_value_Icc (by norm_num : (31/25:ℝ)≤5/4)
    (f:=fun v:ℝ => v^3+v^2-2*v-1) (by fun_prop)
    (show (0:ℝ)∈Set.Icc _ _ by constructor <;> norm_num)

private noncomputable def root : ℝ := Classical.choose root_exists
private theorem root_spec : root∈Set.Icc (31/25:ℝ) (5/4) ∧ root^3+root^2-2*root-1=0 := Classical.choose_spec root_exists

noncomputable def F : Frame where
  r := root
  s := root^2-2
  t := 1-root-root^2
  sum := by ring
  rr := by ring
  ss := by linear_combination (root-1)*root_spec.2
  tt := by linear_combination (root+1)*root_spec.2
  rs := by linear_combination root_spec.2
  st := by linear_combination -root*root_spec.2
  tr := by linear_combination -root_spec.2

theorem limits : 31/25≤F.r ∧ F.r≤5/4 ∧ -1/2≤F.s ∧ F.s≤ -2/5 ∧ -11/6≤F.t ∧ F.t≤ -7/4 := by
  have r1 : 31/25≤root := root_spec.1.1
  have r2 : root≤5/4 := root_spec.1.2
  have low := pow_le_pow_left₀ (by norm_num : 0≤(31/25:ℝ)) r1 2
  have high := pow_le_pow_left₀ (by linarith : 0≤root) r2 2
  change _≤root ∧ root≤_ ∧ _≤root^2-2 ∧ root^2-2≤_ ∧ _≤1-root-root^2 ∧ 1-root-root^2≤_
  refine ⟨r1,r2,?_,?_,?_,?_⟩ <;> nlinarith only [low,high,r1,r2]

def u0 : O := 1+⟨1,0,0⟩
def u1 : O := 1+⟨0,1,0⟩
def u2 : O := 1+⟨0,0,1⟩

theorem units_product : u0*u1*u2= -1 := by decide
theorem units_product_sq : (u0*u1*u2)^2=1 := by rw [units_product]; ring

def traceForm (x : O) : ℤ := 5*(x.a^2+x.b^2+x.c^2)-4*(x.a*x.b+x.b*x.c+x.c*x.a)

theorem trace_lower (x : O) : x.a^2+x.b^2+x.c^2≤traceForm x := by
  unfold traceForm
  nlinarith only [sq_nonneg (x.a-x.b),sq_nonneg (x.b-x.c),sq_nonneg (x.c-x.a)]

private theorem trace_sum (f : Frame) (x : O) : f.ev x+f.cycle.ev x+f.cycle.cycle.ev x= -(x.a+x.b+x.c:ℝ) := by
  change _*f.r+_*f.s+_*f.t+(_*f.s+_*f.t+_*f.r)+(_*f.t+_*f.r+_*f.s)=_
  linear_combination (x.a+x.b+x.c:ℝ)*f.sum

theorem trace_squares (f : Frame) (x : O) :
    (traceForm x:ℝ)=(f.ev x)^2+(f.cycle.ev x)^2+(f.cycle.cycle.ev x)^2 := by
  have hh := trace_sum f (x*x)
  simp only [map_mul,O.a_mul,O.b_mul,O.c_mul,mulCoord] at hh
  push_cast at hh
  dsimp [traceForm]; push_cast
  linear_combination -hh

theorem norm_embeddings (f : Frame) (x : O) :
    (O.N x:ℝ)=f.ev x*f.cycle.ev x*f.cycle.cycle.ev x := by
  have hh := congrArg f.ev (O.norm_product x)
  simp only [map_mul,map_intCast] at hh
  rw [←hh]; dsimp [Frame.ev,Frame.cycle,O.sigma]; ring

@[simp] theorem ev_u0 (f : Frame) : f.ev u0=1+f.r := by
  rw [u0,map_add,map_one]; simp [Frame.ev]
@[simp] theorem ev_u1 (f : Frame) : f.ev u1=1+f.s := by
  rw [u1,map_add,map_one]; simp [Frame.ev]
@[simp] theorem ev_u2 (f : Frame) : f.ev u2=1+f.t := by
  rw [u2,map_add,map_one]; simp [Frame.ev]

end UnitReduction
end BealLayers.SepticDescent

namespace BealLayers.SepticDescent.UnitReduction

def Generated (x : O) : Prop := ∃ m n k : ℕ, x=u0^m*u1^n*u2^k

private def smallTable : List (O × ℕ × ℕ × ℕ) :=
  [
    (⟨-2,-2,-1⟩,0,2,2),
    (⟨-2,-1,-2⟩,2,2,0),
    (⟨-2,-1,-1⟩,0,2,1),
    (⟨-2,0,-1⟩,2,3,1),
    (⟨-1,-2,-2⟩,2,0,2),
    (⟨-1,-2,-1⟩,1,0,2),
    (⟨-1,-2,0⟩,1,2,3),
    (⟨-1,-1,-2⟩,2,1,0),
    (⟨-1,-1,-1⟩,0,0,0),
    (⟨-1,-1,0⟩,0,0,1),
    (⟨-1,-1,1⟩,2,0,3),
    (⟨-1,0,-1⟩,0,1,0),
    (⟨-1,0,0⟩,2,2,1),
    (⟨-1,1,-1⟩,0,3,2),
    (⟨-1,1,1⟩,4,3,1),
    (⟨0,-1,-2⟩,3,1,2),
    (⟨0,-1,-1⟩,1,0,0),
    (⟨0,-1,0⟩,1,2,2),
    (⟨0,0,-1⟩,2,1,2),
    (⟨0,0,1⟩,1,0,1),
    (⟨0,1,0⟩,0,1,1),
    (⟨0,1,1⟩,2,1,1),
    (⟨0,1,2⟩,2,0,1),
    (⟨1,-1,-1⟩,3,2,0),
    (⟨1,-1,1⟩,1,4,3),
    (⟨1,0,0⟩,1,1,0),
    (⟨1,0,1⟩,1,2,1),
    (⟨1,1,-1⟩,3,1,4),
    (⟨1,1,0⟩,1,1,2),
    (⟨1,1,1⟩,1,1,1),
    (⟨1,1,2⟩,3,2,1),
    (⟨1,2,0⟩,0,1,2),
    (⟨1,2,1⟩,2,1,3),
    (⟨1,2,2⟩,3,1,3),
    (⟨2,0,1⟩,1,2,0),
    (⟨2,1,1⟩,1,3,2),
    (⟨2,1,2⟩,3,3,1),
    (⟨2,2,1⟩,1,3,3)]

private def centered (x : Fin 9) : ℤ := (x.val:ℤ)-4

private theorem small_cover : ∀ i j k : Fin 9,
    let z : O := ⟨centered i, centered j, centered k⟩
    traceForm z≤24 → (O.N z).natAbs=1 → z∈smallTable.map Prod.fst := by decide +kernel

private theorem small_witness : ∀ e∈smallTable, e.1=u0^e.2.1*u1^e.2.2.1*u2^e.2.2.2 := by decide +kernel

theorem small_generation {x : O} (ht : traceForm x≤24) (hn : (O.N x).natAbs=1) : Generated x := by
  have box (a : ℤ) (h : a^2≤24) : ∃ i:Fin 9, centered i=a := by
    have ab : -4≤a ∧ a≤4 := by
      constructor
      · by_contra! neg; have le : a≤ -5 := by omega
        nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show a+5≤0 by omega) (show a-5≤0 by omega),h]
      · by_contra! pos; have le : 5≤a := by omega
        nlinarith only [mul_nonneg (show 0≤a-5 by omega) (show 0≤a+5 by omega),h]
    exact ⟨⟨(a+4).toNat,by omega⟩,by dsimp [centered]; omega⟩
  have lower := (trace_lower x).trans ht
  obtain ⟨i,hi⟩ := box x.a (by nlinarith [sq_nonneg x.b,sq_nonneg x.c])
  obtain ⟨j,hj⟩ := box x.b (by nlinarith [sq_nonneg x.a,sq_nonneg x.c])
  obtain ⟨k,hk⟩ := box x.c (by nlinarith [sq_nonneg x.a,sq_nonneg x.b])
  have rep : (⟨centered i,centered j,centered k⟩:O)=x := by ext <;> assumption
  have mem : x∈smallTable.map Prod.fst := by
    have h := small_cover i j k
    dsimp only at h; rw [rep] at h
    exact h ht hn
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  exact ⟨e.2.1,e.2.2.1,e.2.2.2,eq.symm.trans (small_witness e he)⟩

end BealLayers.SepticDescent.UnitReduction

namespace BealLayers.SepticDescent.UnitReduction

private theorem unit_bounds : (1+F.r)^2≤6 ∧ (1+F.s)^2≤3/4 ∧ (1+F.t)^2≤3/4 := by
  obtain ⟨rl,ru,sl,su,tl,tu⟩ := limits
  refine ⟨?_,?_,?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr rl) (sub_nonneg.mpr ru),rl,ru]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr su),sl,su]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr tl) (sub_nonneg.mpr tu),tl,tu]

private theorem shortens {P Q R u v w : ℝ} (small : P^2≤1) (hu : u^2≤6)
    (hv : v^2≤3/4) (hw : w^2≤3/4) (ht : 24<P^2+Q^2+R^2) :
    (u*P)^2+(v*Q)^2+(w*R)^2<P^2+Q^2+R^2 := by
  have h1 := mul_le_mul_of_nonneg_right hu (sq_nonneg P)
  have h2 := mul_le_mul_of_nonneg_right hv (sq_nonneg Q)
  have h3 := mul_le_mul_of_nonneg_right hw (sq_nonneg R)
  nlinarith only [h1,h2,h3,ht,small,sq_nonneg P]

private theorem norm_implies_small {P Q R : ℝ} (h : (P*Q*R)^2=1) : P^2≤1 ∨ Q^2≤1 ∨ R^2≤1 := by
  by_contra! bad
  obtain ⟨hp,hq,hr⟩ := bad
  have h1 : 1*1 < P^2*Q^2 := mul_lt_mul hp hq.le (by norm_num) (sq_nonneg P)
  have h2 : (1:ℝ)*1*1 < P^2*Q^2*R^2 := mul_lt_mul h1 hr.le (by norm_num) (by positivity)
  rw [mul_pow,mul_pow] at h
  linarith

private theorem reduction {x : O} (big : 24<traceForm x) (hn : (O.N x).natAbs=1) :
    traceForm (u0*x)<traceForm x ∨ traceForm (u1*x)<traceForm x ∨ traceForm (u2*x)<traceForm x := by
  have hnorm : (O.N x:ℝ)^2=1 := by
    have hh := congrArg (fun z:ℕ => (z:ℤ)^2) hn
    simp only [Int.natCast_natAbs,sq_abs,Nat.cast_one,one_pow] at hh
    exact_mod_cast hh
  rw [norm_embeddings F x] at hnorm
  have th : (24:ℝ)<(F.ev x)^2+(F.cycle.ev x)^2+(F.cycle.cycle.ev x)^2 := by
    rw [←trace_squares]; exact_mod_cast big
  obtain ⟨h0,h1,h2⟩ := unit_bounds
  have lift (w : O) (e : (F.ev (w*x))^2+(F.cycle.ev (w*x))^2+(F.cycle.cycle.ev (w*x))^2 <
      (F.ev x)^2+(F.cycle.ev x)^2+(F.cycle.cycle.ev x)^2) : traceForm (w*x)<traceForm x := by
    rw [←trace_squares,←trace_squares] at e
    exact_mod_cast e
  rcases norm_implies_small hnorm with case0|case1|case2
  · left; apply lift
    simp only [map_mul,ev_u0]
    change ((1+F.r)*F.ev x)^2+((1+F.s)*F.cycle.ev x)^2+((1+F.t)*F.cycle.cycle.ev x)^2< _
    exact shortens case0 h0 h1 h2 th
  · right; right; apply lift
    have h := shortens case1 h0 h1 h2
      (show (24:ℝ)<(F.cycle.ev x)^2+(F.cycle.cycle.ev x)^2+(F.ev x)^2 by linarith)
    simp only [map_mul,ev_u2]
    change ((1+F.t)*F.ev x)^2+((1+F.r)*F.cycle.ev x)^2+((1+F.s)*F.cycle.cycle.ev x)^2<_
    linarith
  · right; left; apply lift
    have h := shortens case2 h0 h1 h2
      (show (24:ℝ)<(F.cycle.cycle.ev x)^2+(F.ev x)^2+(F.cycle.ev x)^2 by linarith)
    simp only [map_mul,ev_u1]
    change ((1+F.s)*F.ev x)^2+((1+F.t)*F.cycle.ev x)^2+((1+F.r)*F.cycle.cycle.ev x)^2<_
    linarith

private theorem undo0 {x : O} (g : Generated (u0*x)) : Generated x := by
  obtain ⟨a,b,c,h⟩ := g
  refine ⟨a+1,b+2,c+2,?_⟩
  calc x = (u0*u1*u2)^2*x := by rw [units_product_sq,one_mul]
       _ = (u0*x)*(u0*u1^2*u2^2) := by ring
       _ = _ := by rw [h]; simp only [pow_add,pow_one]; ring

private theorem undo1 {x : O} (g : Generated (u1*x)) : Generated x := by
  obtain ⟨a,b,c,h⟩ := g
  refine ⟨a+2,b+1,c+2,?_⟩
  calc x = (u0*u1*u2)^2*x := by rw [units_product_sq,one_mul]
       _ = (u1*x)*(u0^2*u1*u2^2) := by ring
       _ = _ := by rw [h]; simp only [pow_add,pow_one]; ring

private theorem undo2 {x : O} (g : Generated (u2*x)) : Generated x := by
  obtain ⟨a,b,c,h⟩ := g
  refine ⟨a+2,b+2,c+1,?_⟩
  calc x = (u0*u1*u2)^2*x := by rw [units_product_sq,one_mul]
       _ = (u2*x)*(u0^2*u1^2*u2) := by ring
       _ = _ := by rw [h]; simp only [pow_add,pow_one]; ring

private theorem generated_aux (n : ℕ) (x : O) (height : (traceForm x).toNat=n)
    (hn : (O.N x).natAbs=1) : Generated x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases base : traceForm x≤24
    · exact small_generation base hn
    have smaller (w : O) (nw : (O.N w).natAbs=1) (ht : traceForm (w*x)<traceForm x) : Generated (w*x) := by
      have pos : 0≤traceForm (w*x) := le_trans (by positivity) (trace_lower _)
      apply ih (traceForm (w*x)).toNat (by omega) (w*x) rfl
      simp [Int.natAbs_mul,hn,nw]
    rcases reduction (by omega) hn with h0|h1|h2
    · exact undo0 (smaller u0 (by decide) h0)
    · exact undo1 (smaller u1 (by decide) h1)
    · exact undo2 (smaller u2 (by decide) h2)

theorem unit_generated {x : O} (hx : IsUnit x) : Generated x :=
  generated_aux _ x rfl (O.norm_of_unit hx)

end BealLayers.SepticDescent.UnitReduction

namespace BealLayers.SepticDescent

def theta : O := ⟨-1,1,0⟩

theorem septic_away_from_seven {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) : ¬(7:ℤ)∣A ∧ ¬(7:ℤ)∣B := by
  have P : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have noA : ¬(7:ℤ)∣A := by
    rintro ⟨a,ha⟩
    have db : (7:ℤ)∣B := P.dvd_of_dvd_pow (show (7:ℤ)∣B^2 by
      refine ⟨49*a^3-7*a*D^4-D^6,?_⟩
      rw [point,ha]; ring)
    obtain ⟨b,hb⟩ := db
    have dd : (7:ℤ)∣D^6 := by
      refine ⟨7*a^3-a*D^4-b^2,?_⟩
      rw [ha,hb] at point
      linarith only [point]
    exact P.not_unit (cop.isUnit_of_dvd' ⟨a,ha⟩ (P.dvd_of_dvd_pow dd))
  refine ⟨noA,?_⟩
  rintro ⟨b,hb⟩
  apply noA
  apply P.dvd_of_dvd_pow (n:=3)
  refine ⟨7*b^2+A*D^4+D^6,?_⟩
  rw [hb] at point
  linarith only [point]

/-- In the real cubic field the three norm factors are pairwise coprime
at a primitive elliptic point. Extracting the first square leaves a unit. -/
theorem septic_square_up_to_unit {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) :
    ∃ (e : Oˣ) (w : O), (A:O)-(D:O)^2*theta=(e:O)*w^2 := by
  let α := (A:O)-(D:O)^2*theta
  have na : O.N α=B^2 := by
    rw [point]
    simp [α,theta,O.N,normForm,sq,mulCoord]; ring
  have fac : α*(O.sigma α*O.sigma (O.sigma α))=(B:O)^2 := by
    rw [←mul_assoc,O.norm_product,na,Int.cast_pow]
  have ba := (septic_away_from_seven cop point).2
  have zb : IsCoprime (7:ℤ) B := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    have nb : ¬7∣B.natAbs := fun d => ba (Int.natAbs_dvd_natAbs.mp d)
    exact (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr nb
  have cb : IsCoprime (7:O) ((B:O)^2) := by
    have ci := zb.map (Int.castRingHom O)
    norm_num at ci
    exact ci.pow_right
  have ad : IsCoprime α (D:O) := by
    obtain ⟨s,t,ht⟩ := cop.map (Int.castRingHom O)
    refine ⟨s,t+s*(D:O)*theta,?_⟩
    dsimp [α]; linear_combination ht
  have rel (T : O) (nt : O.N (theta-T)=7 ∨ O.N (theta-T)= -7) :
      IsRelPrime α ((A:O)-(D:O)^2*T) := by
    intro g ga gt
    have gd : IsCoprime g (D:O) := by
      obtain ⟨s,t,ht⟩ := ad
      obtain ⟨a,ha⟩ := ga
      refine ⟨s*a,t,?_⟩
      rw [ha] at ht
      linear_combination ht
    have dg : g∣(D:O)^2*(theta-T) := by
      have e : (A:O)-(D:O)^2*T-α=(D:O)^2*(theta-T) := by dsimp [α]; ring
      exact e ▸ dvd_sub gt ga
    have z := gd.pow_right.dvd_of_dvd_mul_left dg
    have ng : g∣(O.N (theta-T):O) :=
      O.norm_product (theta-T) ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _
    have g7 : g∣(7:O) := by
      rcases nt with h|h
      · simpa only [h,Int.cast_ofNat] using ng
      · simpa only [h,Int.cast_neg,Int.cast_ofNat,dvd_neg] using ng
    exact cb.isUnit_of_dvd' g7 (fac ▸ dvd_mul_of_dvd_left ga _)
  have c1 : IsRelPrime α (O.sigma α) := by
    simpa [α] using rel (O.sigma theta) (Or.inl (by decide))
  have c2 : IsRelPrime α (O.sigma (O.sigma α)) := by
    simpa [α] using rel (O.sigma (O.sigma theta)) (Or.inr (by decide))
  letI := UniqueFactorizationMonoid.toGCDMonoid O
  obtain ⟨w,e,he⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr (c1.mul_right c2)) fac
  exact ⟨e,w,he.symm.trans (mul_comm _ _)⟩

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent
open UnitReduction

private theorem split_exponent (u : O) (m : ℕ) :
    u^m=u^(m%2)*(u^(m/2))^2 := by
  conv_lhs => rw [←Nat.mod_add_div m 2]
  rw [pow_add,Nat.mul_comm 2,pow_mul]

theorem positive_unit_classes {e : O} (unit : IsUnit e) (norm : O.N e=1) :
    ∃ w:O, e=w^2 ∨ e=(u1*u2)*w^2 ∨ e=(u0*u2)*w^2 ∨ e=(u0*u1)*w^2 := by
  obtain ⟨a,b,c,he⟩ := unit_generated unit
  let w := u0^(a/2)*u1^(b/2)*u2^(c/2)
  have rep : e=(u0^(a%2)*u1^(b%2)*u2^(c%2))*w^2 := by
    rw [he,split_exponent u0 a,split_exponent u1 b,split_exponent u2 c]
    dsimp only [w]; ring
  have bin (n : ℕ) : n%2=0 ∨ n%2=1 := by omega
  refine ⟨w,?_⟩
  rcases bin a with aa|aa <;> rcases bin b with bb|bb <;> rcases bin c with cc|cc
  · simp [aa,bb,cc] at rep
    exact Or.inl rep
  · simp [aa,bb,cc] at rep
    rw [rep,O.norm_multiply,show O.N (u2)= -1 by decide,pow_two,O.norm_multiply] at norm
    nlinarith only [norm,sq_nonneg (O.N w)]
  · simp [aa,bb,cc] at rep
    rw [rep,O.norm_multiply,show O.N (u1)= -1 by decide,pow_two,O.norm_multiply] at norm
    nlinarith only [norm,sq_nonneg (O.N w)]
  · simp [aa,bb,cc] at rep
    exact Or.inr (Or.inl rep)
  · simp [aa,bb,cc] at rep
    rw [rep,O.norm_multiply,show O.N (u0)= -1 by decide,pow_two,O.norm_multiply] at norm
    nlinarith only [norm,sq_nonneg (O.N w)]
  · simp [aa,bb,cc] at rep
    exact Or.inr (Or.inr (Or.inl rep))
  · simp [aa,bb,cc] at rep
    exact Or.inr (Or.inr (Or.inr rep))
  · simp [aa,bb,cc] at rep
    rw [rep,O.norm_multiply,show O.N (u0*u1*u2)= -1 by decide,pow_two,O.norm_multiply] at norm
    nlinarith only [norm,sq_nonneg (O.N w)]

theorem septic_four_square_classes {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) :
    ∃ w:O, (A:O)-(D:O)^2*theta=w^2 ∨ (A:O)-(D:O)^2*theta=(u1*u2)*w^2 ∨
      (A:O)-(D:O)^2*theta=(u0*u2)*w^2 ∨ (A:O)-(D:O)^2*theta=(u0*u1)*w^2 := by
  obtain ⟨e,v,he⟩ := septic_square_up_to_unit cop point
  have nA : O.N ((A:O)-(D:O)^2*theta)=B^2 := by
    rw [point]; simp [theta,O.N,normForm,sq,mulCoord]; ring
  rw [he,O.norm_multiply,pow_two,O.norm_multiply] at nA
  have ub := O.norm_of_unit e.isUnit
  have b0 : B≠0 := by intro z; exact (septic_away_from_seven cop point).2 (z ▸ dvd_zero _)
  have ne : O.N (e:O)=1 := by
    have ab : |O.N (e:O)|=1 := by rw [←Int.natCast_natAbs,ub]; norm_num
    rcases le_total 0 (O.N (e:O)) with pos|neg
    · rwa [abs_of_nonneg pos] at ab
    · rw [abs_of_nonpos neg] at ab
      have : O.N (e:O)= -1 := by omega
      rw [this] at nA; nlinarith only [nA,sq_nonneg (O.N v),sq_pos_of_ne_zero b0]
  obtain ⟨w,hw|hw|hw|hw⟩ := positive_unit_classes e.isUnit ne
  · exact ⟨w*v,Or.inl (by rw [he,hw]; ring)⟩
  · exact ⟨w*v,Or.inr (Or.inl (by rw [he,hw]; ring))⟩
  · exact ⟨w*v,Or.inr (Or.inr (Or.inl (by rw [he,hw]; ring)))⟩
  · exact ⟨w*v,Or.inr (Or.inr (Or.inr (by rw [he,hw]; ring)))⟩

private theorem theta_ev (f : Frame) : f.ev theta=f.s-f.r := by
  simp [theta,Frame.ev]; ring

theorem septic_real_square_class {A D : ℤ} (dn : D≠0) (w : O) :
    (A:O)-(D:O)^2*theta≠(u1*u2)*w^2 := by
  intro eqn
  obtain ⟨rl,ru,sl,su,tl,tu⟩ := limits
  have e1 := congrArg F.ev eqn
  have e2 := congrArg F.cycle.cycle.ev eqn
  simp only [map_sub,map_mul,map_pow,map_intCast,ev_u1,ev_u2,theta_ev] at e1 e2
  change (A:ℝ)-(D:ℝ)^2*(F.r-F.t)=(1+F.r)*(1+F.s)*(F.cycle.cycle.ev w)^2 at e2
  have pos : 0<(D:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast dn)
  have h1 : (A:ℝ)-(D:ℝ)^2*(F.s-F.r)≤0 := by
    rw [e1]; exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sq_nonneg _)
  have h2 : 0≤(A:ℝ)-(D:ℝ)^2*(F.r-F.t) := by
    rw [e2]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have strict := mul_lt_mul_of_pos_left (show F.s-F.r<F.r-F.t by linarith) pos
  linarith only [strict,h1,h2]

end BealLayers.SepticDescent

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

namespace BealLayers.SepticDescent

/-- A rational point on a monic integral cubic equation has primitive
integral numerator, square denominator and the corresponding integral ordinate. -/
theorem primitive_monic_cubic_coordinates {g s t:ℤ} {x y:ℚ}
    (h:y^2=x^3+(g:ℚ)*x^2+(s:ℚ)*x+t) : ∃ A D B:ℤ, D≠0 ∧ IsCoprime A D ∧
      B^2=A^3+g*A^2*D^2+s*A*D^4+t*D^6 ∧ x=(A:ℚ)/(D:ℚ)^2 ∧ y=(B:ℚ)/(D:ℚ)^3 := by
  let a:=x.num
  let q:ℤ:=x.den
  let F:=a^3+g*a^2*q+s*a*q^2+t*q^3
  have qp : 0<q := by dsimp [q]; exact_mod_cast x.den_pos
  have q0 : (q:ℚ)≠0 := by exact_mod_cast qp.ne'
  have rep : x=(a:ℚ)/q := x.num_div_den.symm
  have aq : IsCoprime a q := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,q] using x.reduced)
  have qf : IsCoprime q F := by
    obtain ⟨u,v,uv⟩ := aq.symm.pow_right (n:=3)
    exact ⟨u-v*(g*a^2+s*a*q+t*q^2),v,by dsimp [F]; linear_combination uv⟩
  have fvalue : y^2*(q:ℚ)^3=(F:ℚ) := by
    rw [rep] at h
    dsimp [F]; push_cast
    field_simp [q0] at h
    linear_combination h
  obtain ⟨k,hk⟩ := RationalTwoDescent.integer_square (z:=y*q^2) (n:=q*F)
    (by push_cast; linear_combination (q:ℚ)*fvalue)
  obtain ⟨d,ed⟩ := Int.sq_of_isCoprime qf hk.symm
  have dq : q=d^2 := by rcases ed with h|h <;> nlinarith only [qp,h,sq_nonneg d]
  have dn : d≠0 := by intro z; simp [dq,z] at qp
  have dq0 : (d:ℚ)≠0 := by exact_mod_cast dn
  have xd : x=(a:ℚ)/(d:ℚ)^2 := by simpa [dq] using rep
  have fy : (y*(d:ℚ)^3)^2=(F:ℚ) := by rw [dq] at fvalue; push_cast at fvalue; linear_combination fvalue
  obtain ⟨b,hb⟩ := RationalTwoDescent.integer_square fy
  have signed : ∃ B:ℤ, B^2=F ∧ (B:ℚ)=y*(d:ℚ)^3 := by
    have sqr : (b:ℚ)^2=(y*(d:ℚ)^3)^2 := fy ▸ (by exact_mod_cast hb)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with pos|neg
    · exact ⟨b,hb,pos⟩
    · exact ⟨-b,by simpa using hb,by push_cast; linear_combination -neg⟩
  obtain ⟨B,BF,By⟩ := signed
  exact ⟨a,d,B,dn,aq.of_isCoprime_of_dvd_right (dq ▸ dvd_pow_self _ (by decide)),
    by dsimp [F] at BF; rw [dq] at BF; linear_combination BF,xd,
    (eq_div_iff (pow_ne_zero _ dq0)).mpr By.symm⟩

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent

open UnitReduction

def modFourRep (z : O) : ZMod 4 × ZMod 4 × ZMod 4 := (z.a,z.b,z.c)

private def localSquare (s : Bool) (x y z : ZMod 4) : ZMod 4 × ZMod 4 × ZMod 4 :=
  let a := mulCoord x y z x y z
  let b := mulCoord y z x y z x
  let c := mulCoord z x y z x y
  if s then (mulCoord 0 0 1 a b c,mulCoord 0 1 0 b c a,mulCoord 1 0 0 c a b)
  else (mulCoord 1 0 0 a b c,mulCoord 0 0 1 b c a,mulCoord 0 1 0 c a b)

private theorem unitSquareReduction (w : O) :
    modFourRep ((u0*u2)*w^2)=localSquare true w.a w.b w.c ∧
    modFourRep ((u0*u1)*w^2)=localSquare false w.a w.b w.c := by
  have p1 : u0*u2=(⟨0,0,1⟩:O) := by decide
  have p2 : u0*u1=(⟨1,0,0⟩:O) := by decide
  rw [p1,p2]
  constructor <;> ext <;> simp [localSquare,modFourRep,sq,mulCoord]

private theorem primitiveSepticShapes {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) :
    modFourRep ((A:O)-(D:O)^2*theta)=(1,3,0) ∨
      modFourRep ((A:O)-(D:O)^2*theta)=(3,3,3) := by
  have red : modFourRep ((A:O)-(D:O)^2*theta)=
      (-(A:ZMod 4)+(D:ZMod 4)^2,-(A:ZMod 4)-(D:ZMod 4)^2,-(A:ZMod 4)) := by
    ext <;> simp [modFourRep,sq,theta,mulCoord] <;> ring
  rw [red]
  have mod := congrArg (fun t:ℤ => (t:ZMod 4)) point
  push_cast at mod
  have prim : 2*(A:ZMod 4)≠0 ∨ 2*(D:ZMod 4)≠0 := by
    by_contra! hh
    obtain ⟨s,t,h⟩ := cop
    have eq := congrArg (fun n:ℤ => (n:ZMod 4)) h
    push_cast at eq
    exact (by decide : (2:ZMod 4)≠0) (by linear_combination -2*eq+(s:ZMod 4)*hh.1+(t:ZMod 4)*hh.2)
  exact (by decide : ∀ a d b : ZMod 4, (2*a≠0 ∨ 2*d≠0) →
    b^2=a^3-7*a*d^4-7*d^6 → (-a+d^2,-a-d^2,-a)=(1,3,0) ∨
       (-a+d^2,-a-d^2,-a)=(3,3,3)) _ _ _ prim mod

theorem septic_shape_excludes_two {alpha : O} (geom : modFourRep alpha=(1,3,0) ∨ modFourRep alpha=(3,3,3)) (w : O) :
    alpha≠(u0*u2)*w^2 ∧ alpha≠(u0*u1)*w^2 := by
  have certificate : ∀ (s : Bool) (x y z : ZMod 4), localSquare s x y z≠(1,3,0) ∧
    localSquare s x y z≠(3,3,3) := by decide
  constructor
  · intro h
    rw [h,(unitSquareReduction w).1] at geom
    exact geom.elim (certificate true _ _ _).1 (certificate true _ _ _).2
  · intro h
    rw [h,(unitSquareReduction w).2] at geom
    exact geom.elim (certificate false _ _ _).1 (certificate false _ _ _).2

/-- Two nontrivial unit square classes are incompatible with primitive
rational coordinates already at the prime two. -/
theorem septic_exclude_two_unit_classes {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3-7*A*D^4-7*D^6) (w : O) :
    ((A:O)-(D:O)^2*theta≠(u0*u2)*w^2) ∧ ((A:O)-(D:O)^2*theta≠(u0*u1)*w^2) := by
  exact septic_shape_excludes_two (primitiveSepticShapes cop point) w

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent

def thetaSecond : O := ⟨21,35,42⟩

theorem second_septic_away_from_seven {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3+98*A^2*D^2+2401*A*D^4+16807*D^6) : ¬(7:ℤ)∣A ∧ ¬(7:ℤ)∣B := by
  have P : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have noA : ¬(7:ℤ)∣A := by
    rintro ⟨a,ha⟩
    have db : (7:ℤ)∣B := P.dvd_of_dvd_pow (show (7:ℤ)∣B^2 by
      refine ⟨49*a^3+686*a^2*D^2+2401*a*D^4+2401*D^6,?_⟩
      rw [point,ha]; ring)
    obtain ⟨b,hb⟩ := db
    have p1 : b^2=7*(a^3+14*a^2*D^2+49*a*D^4+49*D^6) := by
      rw [ha,hb] at point; linarith only [point]
    obtain ⟨c,hc⟩ := P.dvd_of_dvd_pow (show (7:ℤ)∣b^2 from ⟨_,p1⟩)
    have ap : (7:ℤ)∣a^3 := by
      refine ⟨c^2-2*a^2*D^2-7*a*D^4-7*D^6,?_⟩
      rw [hc] at p1; linarith only [p1]
    obtain ⟨e,he⟩ := P.dvd_of_dvd_pow ap
    have p2 : c^2=7*(7*e^3+14*e^2*D^2+7*e*D^4+D^6) := by
      rw [he,hc] at p1; linarith only [p1]
    obtain ⟨f,hf⟩ := P.dvd_of_dvd_pow (show (7:ℤ)∣c^2 from ⟨_,p2⟩)
    have dd : (7:ℤ)∣D^6 := by
      refine ⟨f^2-e^3-2*e^2*D^2-e*D^4,?_⟩
      rw [hf] at p2; linarith only [p2]
    exact P.not_isUnit (cop.isUnit_of_dvd' ⟨a,ha⟩ (P.dvd_of_dvd_pow dd))
  refine ⟨noA,?_⟩
  rintro ⟨b,hb⟩
  apply noA
  apply P.dvd_of_dvd_pow (n:=3)
  refine ⟨7*b^2-14*A^2*D^2-343*A*D^4-2401*D^6,?_⟩
  rw [hb] at point
  linarith only [point]

/-- In the real cubic field the three norm factors are pairwise coprime
at a primitive elliptic point. Extracting the first square leaves a unit. -/
theorem second_septic_square_up_to_unit {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3+98*A^2*D^2+2401*A*D^4+16807*D^6) :
    ∃ (e : Oˣ) (w : O), (A:O)-(D:O)^2*thetaSecond=(e:O)*w^2 := by
  let α := (A:O)-(D:O)^2*thetaSecond
  have na : O.N α=B^2 := by
    rw [point]
    simp [α,thetaSecond,O.N,normForm,sq,mulCoord]; ring
  have fac : α*(O.sigma α*O.sigma (O.sigma α))=(B:O)^2 := by
    rw [←mul_assoc,O.norm_product,na,Int.cast_pow]
  have ba := (second_septic_away_from_seven cop point).2
  have zb : IsCoprime (7:ℤ) B := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    have nb : ¬7∣B.natAbs := fun d => ba (Int.natAbs_dvd_natAbs.mp d)
    exact (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr nb
  have cb : IsCoprime (16807:O) ((B:O)^2) := by
    have ci := zb.map (Int.castRingHom O)
    norm_num at ci
    have h : IsCoprime ((7:O)^5) ((B:O)^2) := ci.pow_left.pow_right
    norm_num at h ⊢; exact h
  have ad : IsCoprime α (D:O) := by
    obtain ⟨s,t,ht⟩ := cop.map (Int.castRingHom O)
    refine ⟨s,t+s*(D:O)*thetaSecond,?_⟩
    dsimp [α]; linear_combination ht
  have rel (T : O) (nt : O.N (thetaSecond-T)=16807 ∨ O.N (thetaSecond-T)= -16807) :
      IsRelPrime α ((A:O)-(D:O)^2*T) := by
    intro g ga gt
    have gd : IsCoprime g (D:O) := by
      obtain ⟨s,t,ht⟩ := ad
      obtain ⟨a,ha⟩ := ga
      refine ⟨s*a,t,?_⟩
      rw [ha] at ht
      linear_combination ht
    have dg : g∣(D:O)^2*(thetaSecond-T) := by
      have e : (A:O)-(D:O)^2*T-α=(D:O)^2*(thetaSecond-T) := by dsimp [α]; ring
      exact e ▸ dvd_sub gt ga
    have z := gd.pow_right.dvd_of_dvd_mul_left dg
    have ng : g∣(O.N (thetaSecond-T):O) :=
      O.norm_product (thetaSecond-T) ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _
    have g7 : g∣(16807:O) := by
      rcases nt with h|h
      · simpa only [h,Int.cast_ofNat] using ng
      · simpa only [h,Int.cast_neg,Int.cast_ofNat,dvd_neg] using ng
    exact cb.isUnit_of_dvd' g7 (fac ▸ dvd_mul_of_dvd_left ga _)
  have c1 : IsRelPrime α (O.sigma α) := by
    simpa [α] using rel (O.sigma thetaSecond) (by decide)
  have c2 : IsRelPrime α (O.sigma (O.sigma α)) := by
    simpa [α] using rel (O.sigma (O.sigma thetaSecond)) (by decide)
  let := UniqueFactorizationMonoid.toGCDMonoid O
  obtain ⟨w,e,he⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr (c1.mul_right c2)) fac
  exact ⟨e,w,he.symm.trans (mul_comm _ _)⟩

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent

private def traceSecondU (u : O) : ℤ := -(u.a+u.b+u.c)

private def symSecondU (u : O) : ℤ := traceSecondU (u*O.sigma u)

private theorem septic_second_symmetric_sums (u : O) (A D : ℤ)
    (hs : u^2=(A:O)-(D:O)^2*thetaSecond) :
    (traceSecondU u)^2-2*symSecondU u=3*A+98*D^2 ∧
      (symSecondU u)^2-2*traceSecondU u*O.N u=3*A^2+196*A*D^2+2401*D^4 ∧
      (O.N u)^2=A^3+98*A^2*D^2+2401*A*D^4+16807*D^6 := by
  let V := (A:O)-(D:O)^2*thetaSecond
  have h1 : (traceSecondU u)^2-2*symSecondU u=traceSecondU (u^2) := by
    simp [traceSecondU,symSecondU,O.sigma,sq,mulCoord,thetaSecond]; ring
  have h2 : (symSecondU u)^2-2*traceSecondU u*O.N u=symSecondU (u^2) := by
    simp [traceSecondU,symSecondU,O.sigma,O.N,normForm,sq,mulCoord,thetaSecond]; ring
  have h3 : (O.N u)^2=O.N (u^2) := by rw [sq,sq,O.norm_multiply]
  rw [hs] at h1 h2 h3
  refine ⟨h1.trans ?_,h2.trans ?_,h3.trans ?_⟩
  · simp [traceSecondU,sq,mulCoord,thetaSecond]; ring
  · simp [symSecondU,traceSecondU,O.sigma,sq,mulCoord,thetaSecond]; ring
  · simp [O.N,normForm,sq,mulCoord,thetaSecond]; ring

private theorem second_halving_from_symmetric_sums {a q r s : ℚ}
    (e1 : q^2-2*r=3*a+98) (e2 : r^2-2*q*s=3*a^2+196*a+2401) (e3 : s^2=a^3+98*a^2+2401*a+16807) :
    ∃ u v : ℚ, v^2=u^3+98*u^2+2401*u+16807 ∧
      a*(4*(u^3+98*u^2+2401*u+16807))=u^4-4802*u^2-134456*u-823543 := by
  let u := a+r
  let v := s-q*r
  have curve : v^2=u^3+98*u^2+2401*u+16807 := by
    dsimp [u,v]; linear_combination e3+r*e2+r^2*e1
  have tangent : 3*u^2+196*u+2401= -2*q*v := by dsimp [u,v]; linear_combination -e2-2*r*e1
  have sum : q^2=a+2*u+98 := by dsimp [u]; linear_combination e1
  have dup : (3*u^2+196*u+2401)^2=4*(a+2*u+98)*(u^3+98*u^2+2401*u+16807) := by
    calc _ = 4*q^2*v^2 := by rw [tangent]; ring
         _ = _ := by rw [curve,sum]
  exact ⟨u,v,curve,by linear_combination -dup⟩

/-- A square root in the real cubic field gives a rational half point on
the septic descent elliptic curve, with the duplication identity written
homogeneously so that it also applies at zeros of its denominator. -/
theorem second_septic_rational_halving {A D : ℤ} {U : O} (D0 : D≠0)
    (hs : U^2=(A:O)-(D:O)^2*thetaSecond) :
    ∃ u v : ℚ, v^2=u^3+98*u^2+2401*u+16807 ∧
      ((A:ℚ)/(D:ℚ)^2)*(4*(u^3+98*u^2+2401*u+16807))=u^4-4802*u^2-134456*u-823543 := by
  obtain ⟨s1,s2,s3⟩ := septic_second_symmetric_sums U A D hs
  let q : ℚ := traceSecondU U
  let r : ℚ := symSecondU U
  let s : ℚ := O.N U
  have e1 : q^2-2*r=3*(A:ℚ)+98*(D:ℚ)^2 := by dsimp only [q,r]; exact_mod_cast s1
  have e2 : r^2-2*q*s=3*(A:ℚ)^2+196*A*(D:ℚ)^2+2401*(D:ℚ)^4 := by dsimp only [q,r,s]; exact_mod_cast s2
  have e3 : s^2=(A:ℚ)^3+98*(A:ℚ)^2*(D:ℚ)^2+2401*A*(D:ℚ)^4+16807*(D:ℚ)^6 := by dsimp only [s]; exact_mod_cast s3
  have dn : (D:ℚ)≠0 := by exact_mod_cast D0
  apply second_halving_from_symmetric_sums (q:=q/D) (r:=r/(D:ℚ)^2) (s:=s/(D:ℚ)^3)
  · field_simp; linear_combination e1
  · field_simp; linear_combination e2
  · field_simp; linear_combination e3

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent
open UnitReduction

theorem second_septic_four_square_classes {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3+98*A^2*D^2+2401*A*D^4+16807*D^6) :
    ∃ w:O, (A:O)-(D:O)^2*thetaSecond=w^2 ∨ (A:O)-(D:O)^2*thetaSecond=(u1*u2)*w^2 ∨
      (A:O)-(D:O)^2*thetaSecond=(u0*u2)*w^2 ∨ (A:O)-(D:O)^2*thetaSecond=(u0*u1)*w^2 := by
  obtain ⟨e,v,he⟩ := second_septic_square_up_to_unit cop point
  have nA : O.N ((A:O)-(D:O)^2*thetaSecond)=B^2 := by
    rw [point]; simp [thetaSecond,O.N,normForm,sq,mulCoord]; ring
  rw [he,O.norm_multiply,pow_two,O.norm_multiply] at nA
  have ub := O.norm_of_unit e.isUnit
  have b0 : B≠0 := by intro z; exact (second_septic_away_from_seven cop point).2 (z ▸ dvd_zero _)
  have ne : O.N (e:O)=1 := by
    have ab : |O.N (e:O)|=1 := by rw [←Int.natCast_natAbs,ub]; norm_num
    rcases le_total 0 (O.N (e:O)) with pos|neg
    · rwa [abs_of_nonneg pos] at ab
    · rw [abs_of_nonpos neg] at ab
      have : O.N (e:O)= -1 := by omega
      rw [this] at nA; nlinarith only [nA,sq_nonneg (O.N v),sq_pos_of_ne_zero b0]
  obtain ⟨w,hw|hw|hw|hw⟩ := positive_unit_classes e.isUnit ne
  · exact ⟨w*v,Or.inl (by rw [he,hw]; ring)⟩
  · exact ⟨w*v,Or.inr (Or.inl (by rw [he,hw]; ring))⟩
  · exact ⟨w*v,Or.inr (Or.inr (Or.inl (by rw [he,hw]; ring)))⟩
  · exact ⟨w*v,Or.inr (Or.inr (Or.inr (by rw [he,hw]; ring)))⟩

private theorem thetaSecond_ev (f : Frame) : f.ev thetaSecond=21*f.r+35*f.s+42*f.t := by
  simp [thetaSecond,Frame.ev]

theorem second_septic_real_square_class {A D : ℤ} (dn : D≠0) (w : O) :
    (A:O)-(D:O)^2*thetaSecond≠(u1*u2)*w^2 := by
  intro eqn
  obtain ⟨rl,ru,sl,su,tl,tu⟩ := limits
  have e1 := congrArg F.ev eqn
  have e2 := congrArg F.cycle.cycle.ev eqn
  simp only [map_sub,map_mul,map_pow,map_intCast,ev_u1,ev_u2,thetaSecond_ev] at e1 e2
  change (A:ℝ)-(D:ℝ)^2*(21*F.t+35*F.r+42*F.s)=(1+F.r)*(1+F.s)*(F.cycle.cycle.ev w)^2 at e2
  have pos : 0<(D:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast dn)
  have h1 : (A:ℝ)-(D:ℝ)^2*(21*F.r+35*F.s+42*F.t)≤0 := by
    rw [e1]; exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sq_nonneg _)
  have h2 : 0≤(A:ℝ)-(D:ℝ)^2*(21*F.t+35*F.r+42*F.s) := by
    rw [e2]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have strict := mul_lt_mul_of_pos_left (show 21*F.r+35*F.s+42*F.t<21*F.t+35*F.r+42*F.s by linarith) pos
  linarith only [strict,h1,h2]

private theorem second_septic_shapes {A D B : ℤ} (cop : IsCoprime A D)
    (point : B^2=A^3+98*A^2*D^2+2401*A*D^4+16807*D^6) :
    modFourRep ((A:O)-(D:O)^2*thetaSecond)=(1,3,0) ∨
      modFourRep ((A:O)-(D:O)^2*thetaSecond)=(3,3,3) := by
  have red : modFourRep ((A:O)-(D:O)^2*thetaSecond)=
      (-(A:ZMod 4)-21*(D:ZMod 4)^2,-(A:ZMod 4)-35*(D:ZMod 4)^2,-(A:ZMod 4)-42*(D:ZMod 4)^2) := by
    ext <;> simp [modFourRep,sq,thetaSecond,mulCoord] <;> ring
  rw [red]
  have mod := congrArg (fun t:ℤ => (t:ZMod 4)) point
  push_cast at mod
  have prim : 2*(A:ZMod 4)≠0 ∨ 2*(D:ZMod 4)≠0 := by
    by_contra! hh
    obtain ⟨s,t,h⟩ := cop
    have eq := congrArg (fun n:ℤ => (n:ZMod 4)) h
    push_cast at eq
    exact (by decide : (2:ZMod 4)≠0) (by linear_combination -2*eq+(s:ZMod 4)*hh.1+(t:ZMod 4)*hh.2)
  exact (by decide : ∀ a d b : ZMod 4, (2*a≠0 ∨ 2*d≠0) →
    b^2=a^3+98*a^2*d^2+2401*a*d^4+16807*d^6 →
      (-a-21*d^2,-a-35*d^2,-a-42*d^2)=(1,3,0) ∨
       (-a-21*d^2,-a-35*d^2,-a-42*d^2)=(3,3,3)) _ _ _ prim mod

theorem second_septic_integral_square {A D B : ℤ} (dn : D≠0) (co : IsCoprime A D)
    (point : B^2=A^3+98*A^2*D^2+2401*A*D^4+16807*D^6) : ∃ w:O, w^2=(A:O)-(D:O)^2*thetaSecond := by
  have alt := septic_shape_excludes_two (second_septic_shapes co point)
  obtain ⟨w,h|h|h|h⟩ := second_septic_four_square_classes co point
  · exact ⟨w,h.symm⟩
  · exact False.elim (second_septic_real_square_class dn w h)
  · exact False.elim ((alt w).1 h)
  · exact False.elim ((alt w).2 h)

theorem second_septic_halving (x y : ℚ) (p : y^2=x^3+98*x^2+2401*x+16807) :
    ∃ u v : ℚ, v^2=u^3+98*u^2+2401*u+16807 ∧
      x*(4*(u^3+98*u^2+2401*u+16807))=u^4-4802*u^2-134456*u-823543 := by
  obtain ⟨A,D,B,dn,co,eqn,rfl,_⟩ := primitive_monic_cubic_coordinates (g:=98) (s:=2401) (t:=16807) (x:=x) (y:=y) (by norm_num; exact p)
  obtain ⟨u,hu⟩ := second_septic_integral_square dn co eqn
  exact second_septic_rational_halving dn hu

end BealLayers.SepticDescent

namespace BealLayers.SepticHeight

private def N (a b:ℤ) := a^4+14*a^2*b^2+56*a*b^3+49*b^4
private def D (a b:ℤ) := 4*b*(a^3-7*a*b^2-7*b^3)
private def A (a b:ℤ) := 4*a^3-28*a^2*b+28*a*b^2+84*b^3
private def B (a b:ℤ) := 7*a^3-21*a^2*b+70*a*b^2+147*b^3
private def C (a b:ℤ) := -12*a^2*b+112*b^3
private def E (a b:ℤ) := 3*a^3+35*a*b^2+189*b^3

private theorem identities (a b:ℤ) :
    4*a^7=A a b*N a b+B a b*D a b ∧ 196*b^7=C a b*N a b+E a b*D a b := by
  constructor <;> dsimp [A,B,C,E,N,D] <;> ring

private theorem finite_common {a b g:ℤ} (c:IsCoprime a b) (n:g∣N a b) (d:g∣D a b) : g∣196 := by
  have pair := identities a b
  have aa : g∣4*a^7 := pair.1 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have bb : g∣196*b^7 := pair.2 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have aaa : g∣196*a^7 := (show (4:ℤ)*a^7 ∣ 196*a^7 by use 49; ring) |> aa.trans
  obtain ⟨s,t,st⟩ := (c.pow_left (m:=7)).pow_right (n:=7)
  have comb := dvd_add (dvd_mul_of_dvd_right aaa s) (dvd_mul_of_dvd_right bb t)
  have e : s*(196*a^7)+t*(196*b^7)=196 := by linear_combination 196*st
  rwa [e] at comb

theorem cubic_bound (a b H u v w t:ℤ) (ha:|a|≤H) (hb:|b|≤H) :
    |u*a^3+v*a^2*b+w*a*b^2+t*b^3|≤(|u|+|v|+|w|+|t|)*H^3 := by
  have bound : 0≤H := (abs_nonneg a).trans ha
  calc
    _ ≤ |u*a^3|+|v*a^2*b|+|w*a*b^2|+|t*b^3| := by
      apply (abs_add_le ..).trans
      gcongr
      apply (abs_add_le ..).trans
      gcongr
      exact abs_add_le ..
    _ ≤ |u| * H^3+|v| * H^2*H+|w| * H*H^2+|t| * H^3 := by
      simp only [abs_mul,abs_pow]
      gcongr
    _ = _ := by ring

private theorem arch_bound (a b:ℤ) (bp:0<b) :
    (max a.natAbs b.natAbs)^4≤98*max (N a b).natAbs (D a b).natAbs := by
  let H := max |a| |b|
  let M := max |N a b| |D a b|
  have ha : |a|≤H := le_max_left ..
  have hb : |b|≤H := le_max_right ..
  have hp : 0<H := (abs_pos.mpr bp.ne').trans_le hb
  have Nl : |N a b|≤M := le_max_left ..
  have Dl : |D a b|≤M := le_max_right ..
  have Mp : 0≤M := (abs_nonneg _).trans Nl
  have cA : |A a b|≤144*H^3 := by
    simpa [A,sub_eq_add_neg] using cubic_bound a b H 4 (-28) 28 84 ha hb
  have cB : |B a b|≤245*H^3 := by
    simpa [B,sub_eq_add_neg] using cubic_bound a b H 7 (-21) 70 147 ha hb
  have cC : |C a b|≤124*H^3 := by
    simpa [C] using cubic_bound a b H 0 (-12) 0 112 ha hb
  have cE : |E a b|≤227*H^3 := by
    simpa [E] using cubic_bound a b H 3 0 35 189 ha hb
  have collect {s u v w k l:ℤ} (eq:s*w^7=u*N a b+v*D a b) (sp:0 ≤ s)
      (eu:|u|≤k*H^3) (ev:|v|≤l*H^3) : s*|w|^7≤(k+l)*H^3*M := by
    calc s*|w|^7 = |s*w^7| := by rw [abs_mul,abs_pow,abs_of_nonneg sp]
         _ ≤ |u*N a b|+|v*D a b| := eq ▸ abs_add_le ..
         _ ≤ (k*H^3)*M+(l*H^3)*M := by
           simp only [abs_mul]
           exact add_le_add (mul_le_mul eu Nl (abs_nonneg _) ((abs_nonneg _).trans eu))
             (mul_le_mul ev Dl (abs_nonneg _) ((abs_nonneg _).trans ev))
         _ = _ := by ring
  have a7 := collect (identities a b).1 (by decide) cA cB
  have b7 := collect (identities a b).2 (by decide) cC cE
  have cap : H^4≤98*M := by
    apply le_of_mul_le_mul_right (a:=H^3) _ (by positivity)
    rcases le_total |a| |b| with lo|hi
    · have h : H=|b| := max_eq_right lo
      rw [←h] at b7
      nlinarith only [b7,mul_nonneg (pow_nonneg hp.le 3) Mp]
    · have h : H=|a| := max_eq_left hi
      rw [←h] at a7
      nlinarith only [a7,mul_nonneg (pow_nonneg hp.le 3) Mp]
  exact_mod_cast (show (max (a.natAbs:ℤ) (b.natAbs:ℤ))^4≤
    98*max ((N a b).natAbs:ℤ) ((D a b).natAbs:ℤ) by simpa [H,M,Int.natCast_natAbs] using cap)

private def H (x:ℚ) := max x.num.natAbs x.den

theorem reduced_scale {x : ℚ} {p q : ℤ} (q0 : q≠0) (hv : x=(p:ℚ)/q) :
    ∃ g : ℤ, g≠0 ∧ p=g*x.num ∧ q=g*(x.den:ℤ) := by
  have dx : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  have eq : p*(x.den:ℤ)=x.num*q := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast q0) (by exact_mod_cast x.den_ne_zero)).mp
      (hv.symm.trans x.num_div_den.symm)
  have cop := (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced) :
    IsCoprime x.num (x.den:ℤ)).isRelPrime
  have bd : (x.den:ℤ)∣q := cop.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  obtain ⟨g,hg⟩ := bd
  refine ⟨g,fun z => q0 (by simpa [z] using hg),?_,by simpa [mul_comm] using hg⟩
  apply mul_right_cancel₀ dx
  rw [eq,hg]; ring

private theorem no_rational_root (u:ℚ) : u^3-7*u-7≠0 := by
  intro eq
  let a := u.num
  let b : ℤ := u.den
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast u.den_ne_zero
  have eqZ : a^3-7*a*b^2-7*b^3=0 := by
    rw [ub] at eq
    field_simp [b0] at eq
    exact_mod_cast (show (a:ℚ)^3-7*a*(b:ℚ)^2-7*(b:ℚ)^3=0 by linear_combination eq)
  have em := congrArg (fun v:ℤ => (v:ZMod 2)) eqZ
  push_cast at em
  obtain ⟨aa,bb⟩ := (by decide : ∀ a b : ZMod 2, a^3-7*a*b^2-7*b^3=0 → a=0 ∧ b=0) a b em
  have pa := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp aa)
  have pb := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp bb)
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (by simpa [a] using pa)
    (by simpa [b] using pb)) u.reduced

private theorem growth {x u:ℚ} (eq:x*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49) :
    H u^4≤19208*H x := by
  let a := u.num
  let b : ℤ := u.den
  have bp : 0<b := by dsimp [b]; exact_mod_cast u.den_pos
  have b0 : (b:ℚ)≠0 := by exact_mod_cast bp.ne'
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have de : (D a b:ℚ)=4*(u^3-7*u-7)*(b:ℚ)^4 := by
    dsimp [D]; push_cast; rw [ub]; field_simp <;> ring
  have dn : D a b≠0 := by
    have h : (D a b:ℚ)≠0 := de ▸ mul_ne_zero (mul_ne_zero (by decide) (no_rational_root u)) (pow_ne_zero _ b0)
    exact_mod_cast h
  have val : x=(N a b:ℚ)/(D a b:ℚ) := by
    apply (eq_div_iff (by exact_mod_cast dn)).mpr
    rw [de,←mul_assoc,eq,ub]
    dsimp [N]; push_cast; field_simp <;> ring
  obtain ⟨g,_,ng,dg⟩ := reduced_scale dn val
  have gc := finite_common (Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using u.reduced))
    (show g∣N a b from ⟨_,ng⟩) (show g∣D a b from ⟨_,dg⟩)
  have lim : g.natAbs≤196 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr gc)
  have v := arch_bound a b bp
  have fact : max (N a b).natAbs (D a b).natAbs=g.natAbs*H x := by
    rw [ng,dg,Int.natAbs_mul,Int.natAbs_mul,Nat.mul_max_mul_left]; rfl
  rw [fact] at v
  exact v.trans (by rw [←mul_assoc]; gcongr; omega)

private def quartic (a b:ℤ) := a^3*b-7*a*b^3-7*b^4
private theorem terminal : ∀ s:Bool, ∀ a b:Fin 27, 0<b.val →
    let F := quartic (if s then (a.val:ℤ) else -(a.val:ℤ)) b.val
    ¬(0≤F ∧ F.toNat.sqrt^2=F.toNat) := by decide +kernel

/-- Everywhere rational halving on y²=x³−7x−7 forces the affine locus to be empty. -/
theorem no_points_of_halving
    (half : ∀ x y:ℚ, y^2=x^3-7*x-7 → ∃ u v:ℚ, v^2=u^3-7*u-7 ∧
      x*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49) (x y:ℚ) : y^2≠x^3-7*x-7 := by
  intro eq
  classical
  let P := fun n:ℕ => ∃ x y:ℚ, y^2=x^3-7*x-7 ∧ H x=n
  have existsP : ∃ n, P n := ⟨_,x,y,eq,rfl⟩
  obtain ⟨s,t,pt,ht⟩ := Nat.find_spec existsP
  obtain ⟨u,v,pu,du⟩ := half s t pt
  have small := Nat.find_min' existsP (show P (H u) from ⟨_,_,pu,rfl⟩)
  rw [←ht] at small
  have grow := (growth du).trans (Nat.mul_le_mul_left 19208 small)
  have cap : H u<27 := by
    by_contra! big
    have h3 := Nat.pow_le_pow_left big 3
    nlinarith only [grow,h3,Nat.mul_le_mul_right (H u) h3,big]
  let a:=u.num
  let b:=u.den
  have ca : a.natAbs<27 := (le_max_left ..).trans_lt cap
  have cb : b<27 := (le_max_right ..).trans_lt cap
  have base : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by exact_mod_cast u.den_ne_zero
  rw [base] at pu
  field_simp [b0] at pu
  have square : IsSquare ((quartic a b:ℤ):ℚ) := by
    refine ⟨v*b^2,?_⟩
    dsimp [quartic]; push_cast
    linear_combination -(b:ℚ)*pu
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp square
  have sq : 0≤quartic a b ∧ (quartic a b).toNat.sqrt^2=(quartic a b).toNat := by
    rw [hw]
    constructor
    · exact mul_self_nonneg _
    · have ee : w*w=(w.natAbs*w.natAbs:ℕ) := by push_cast; rw [←sq,←sq,sq_abs]
      rw [ee,Int.toNat_natCast,Nat.sqrt_eq,pow_two]
  have sign : ∃ k:Bool, (if k then (a.natAbs:ℤ) else -(a.natAbs:ℤ))=a := by
    by_cases z : 0≤a
    · exact ⟨true,by simp [Int.natCast_natAbs,abs_of_nonneg z]⟩
    · exact ⟨false,by simp [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge z)]⟩
  obtain ⟨k,hk⟩ := sign
  have fin := terminal k ⟨_,ca⟩ ⟨_,cb⟩ u.den_pos
  dsimp only at fin
  rw [hk] at fin
  exact fin sq

end BealLayers.SepticHeight

namespace BealLayers.SepticCycloHeight

private def N (a b:ℤ) := 7*a^4-14*a^2*b^2-8*a*b^3-b^4
private def D (a b:ℤ) := 4*b*(7*a^3+14*a^2*b+7*a*b^2+b^3)
private def A (a b:ℤ) := 28*a^3-140*a^2*b-84*a*b^2-12*b^3
private def B (a b:ℤ) := 35*a^3-35*a^2*b-24*a*b^2-3*b^3
private def C (a b:ℤ) := -84*a^2*b-112*a*b^2
private def E (a b:ℤ) := 21*a^3-14*a^2*b-35*a*b^2+b^3

private theorem identities (a b:ℤ) :
    196*a^7=A a b*N a b+B a b*D a b ∧ 4*b^7=C a b*N a b+E a b*D a b := by
  constructor <;> dsimp [A,B,C,E,N,D] <;> ring

private theorem finite_common {a b g:ℤ} (c:IsCoprime a b) (n:g∣N a b) (d:g∣D a b) : g∣196 := by
  have pair := identities a b
  have aa : g∣196*a^7 := pair.1 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have bb : g∣4*b^7 := pair.2 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have bbb : g∣196*b^7 := (show (4:ℤ)*b^7 ∣ 196*b^7 by use 49; ring) |> bb.trans
  obtain ⟨s,t,st⟩ := (c.pow_left (m:=7)).pow_right (n:=7)
  have comb := dvd_add (dvd_mul_of_dvd_right aa s) (dvd_mul_of_dvd_right bbb t)
  have e : s*(196*a^7)+t*(196*b^7)=196 := by linear_combination 196*st
  rwa [e] at comb

private theorem arch_bound (a b:ℤ) (bp:0<b) :
    (max a.natAbs b.natAbs)^4≤67*max (N a b).natAbs (D a b).natAbs := by
  let H := max |a| |b|
  let M := max |N a b| |D a b|
  have ha : |a|≤H := le_max_left ..
  have hb : |b|≤H := le_max_right ..
  have hp : 0<H := (abs_pos.mpr bp.ne').trans_le hb
  have Nl : |N a b|≤M := le_max_left ..
  have Dl : |D a b|≤M := le_max_right ..
  have Mp : 0≤M := (abs_nonneg _).trans Nl
  have cA : |A a b|≤264*H^3 := by
    simpa [A,sub_eq_add_neg] using BealLayers.SepticHeight.cubic_bound a b H 28 (-140) (-84) (-12) ha hb
  have cB : |B a b|≤97*H^3 := by
    simpa [B,sub_eq_add_neg] using BealLayers.SepticHeight.cubic_bound a b H 35 (-35) (-24) (-3) ha hb
  have cC : |C a b|≤196*H^3 := by
    simpa [C,sub_eq_add_neg] using BealLayers.SepticHeight.cubic_bound a b H 0 (-84) (-112) 0 ha hb
  have cE : |E a b|≤71*H^3 := by
    simpa [E,sub_eq_add_neg] using BealLayers.SepticHeight.cubic_bound a b H 21 (-14) (-35) 1 ha hb
  have collect {s u v w k l:ℤ} (eq:s*w^7=u*N a b+v*D a b) (sp:0 ≤ s)
      (eu:|u|≤k*H^3) (ev:|v|≤l*H^3) : s*|w|^7≤(k+l)*H^3*M := by
    calc s*|w|^7 = |s*w^7| := by rw [abs_mul,abs_pow,abs_of_nonneg sp]
         _ ≤ |u*N a b|+|v*D a b| := eq ▸ abs_add_le ..
         _ ≤ (k*H^3)*M+(l*H^3)*M := by
           simp only [abs_mul]
           exact add_le_add (mul_le_mul eu Nl (abs_nonneg _) ((abs_nonneg _).trans eu))
             (mul_le_mul ev Dl (abs_nonneg _) ((abs_nonneg _).trans ev))
         _ = _ := by ring
  have a7 := collect (identities a b).1 (by decide) cA cB
  have b7 := collect (identities a b).2 (by decide) cC cE
  have cap : H^4≤67*M := by
    apply le_of_mul_le_mul_right (a:=H^3) _ (by positivity)
    rcases le_total |a| |b| with lo|hi
    · have h : H=|b| := max_eq_right lo
      rw [←h] at b7
      nlinarith only [b7,mul_nonneg (pow_nonneg hp.le 3) Mp]
    · have h : H=|a| := max_eq_left hi
      rw [←h] at a7
      nlinarith only [a7,mul_nonneg (pow_nonneg hp.le 3) Mp]
  exact_mod_cast (show (max (a.natAbs:ℤ) (b.natAbs:ℤ))^4≤
    67*max ((N a b).natAbs:ℤ) ((D a b).natAbs:ℤ) by simpa [H,M,Int.natCast_natAbs] using cap)

private def H (x:ℚ) := max x.num.natAbs x.den

private theorem no_rational_root (u:ℚ) : 7*u^3+14*u^2+7*u+1≠0 := by
  intro eq
  let a := u.num
  let b : ℤ := u.den
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast u.den_ne_zero
  have eqZ : 7*a^3+14*a^2*b+7*a*b^2+b^3=0 := by
    rw [ub] at eq
    field_simp [b0] at eq
    exact_mod_cast (show 7*(a:ℚ)^3+14*(a:ℚ)^2*b+7*a*(b:ℚ)^2+(b:ℚ)^3=0 by linear_combination eq)
  have em := congrArg (fun v:ℤ => (v:ZMod 2)) eqZ
  push_cast at em
  obtain ⟨aa,bb⟩ := (by decide : ∀ a b : ZMod 2, 7*a^3+14*a^2*b+7*a*b^2+b^3=0 → a=0 ∧ b=0) a b em
  have pa := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp aa)
  have pb := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp bb)
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (by simpa [a] using pa)
    (by simpa [b] using pb)) u.reduced

private theorem growth {x u:ℚ} (eq:x*(4*(7*u^3+14*u^2+7*u+1))=7*u^4-14*u^2-8*u-1) :
    H u^4≤13132*H x := by
  let a := u.num
  let b : ℤ := u.den
  have bp : 0<b := by dsimp [b]; exact_mod_cast u.den_pos
  have b0 : (b:ℚ)≠0 := by exact_mod_cast bp.ne'
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have de : (D a b:ℚ)=4*(7*u^3+14*u^2+7*u+1)*(b:ℚ)^4 := by
    dsimp [D]; push_cast; rw [ub]; field_simp <;> ring
  have dn : D a b≠0 := by
    have h : (D a b:ℚ)≠0 := de ▸ mul_ne_zero (mul_ne_zero (by decide) (no_rational_root u)) (pow_ne_zero _ b0)
    exact_mod_cast h
  have val : x=(N a b:ℚ)/(D a b:ℚ) := by
    apply (eq_div_iff (by exact_mod_cast dn)).mpr
    rw [de,←mul_assoc,eq,ub]
    dsimp [N]; push_cast; field_simp <;> ring
  obtain ⟨g,_,ng,dg⟩ := BealLayers.SepticHeight.reduced_scale dn val
  have gc := finite_common (Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using u.reduced))
    (show g∣N a b from ⟨_,ng⟩) (show g∣D a b from ⟨_,dg⟩)
  have lim : g.natAbs≤196 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr gc)
  have v := arch_bound a b bp
  have fact : max (N a b).natAbs (D a b).natAbs=g.natAbs*H x := by
    rw [ng,dg,Int.natAbs_mul,Int.natAbs_mul,Nat.mul_max_mul_left]; rfl
  rw [fact] at v
  exact v.trans (by rw [←mul_assoc]; gcongr; omega)

private def quartic (a b:ℤ) := 7*(7*a^3*b+14*a^2*b^2+7*a*b^3+b^4)
private theorem terminal : ∀ s:Bool, ∀ a b:Fin 24, 0<b.val →
    let F := quartic (if s then (a.val:ℤ) else -(a.val:ℤ)) b.val
    ¬(0≤F ∧ F.toNat.sqrt^2=F.toNat) := by decide +kernel

/-- Everywhere rational halving on 7y²=7x³+14x²+7x+1 forces the affine locus to be empty. -/
theorem no_points_of_halving
    (half : ∀ x y:ℚ, 7*y^2=7*x^3+14*x^2+7*x+1 → ∃ u v:ℚ, 7*v^2=7*u^3+14*u^2+7*u+1 ∧
      x*(4*(7*u^3+14*u^2+7*u+1))=7*u^4-14*u^2-8*u-1) (x y:ℚ) : 7*y^2≠7*x^3+14*x^2+7*x+1 := by
  intro eq
  classical
  let P := fun n:ℕ => ∃ x y:ℚ, 7*y^2=7*x^3+14*x^2+7*x+1 ∧ H x=n
  have existsP : ∃ n, P n := ⟨_,x,y,eq,rfl⟩
  obtain ⟨s,t,pt,ht⟩ := Nat.find_spec existsP
  obtain ⟨u,v,pu,du⟩ := half s t pt
  have small := Nat.find_min' existsP (show P (H u) from ⟨_,_,pu,rfl⟩)
  rw [←ht] at small
  have grow := (growth du).trans (Nat.mul_le_mul_left 13132 small)
  have cap : H u<24 := by
    by_contra! big
    have h3 := Nat.pow_le_pow_left big 3
    nlinarith only [grow,h3,Nat.mul_le_mul_right (H u) h3,big]
  let a:=u.num
  let b:=u.den
  have ca : a.natAbs<24 := (le_max_left ..).trans_lt cap
  have cb : b<24 := (le_max_right ..).trans_lt cap
  have base : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by exact_mod_cast u.den_ne_zero
  rw [base] at pu
  field_simp [b0] at pu
  have square : IsSquare ((quartic a b:ℤ):ℚ) := by
    refine ⟨7*v*b^2,?_⟩
    dsimp [quartic]; push_cast
    linear_combination -7*(b:ℚ)*pu
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp square
  have sq : 0≤quartic a b ∧ (quartic a b).toNat.sqrt^2=(quartic a b).toNat := by
    rw [hw]
    constructor
    · exact mul_self_nonneg _
    · have ee : w*w=(w.natAbs*w.natAbs:ℕ) := by push_cast; rw [←sq,←sq,sq_abs]
      rw [ee,Int.toNat_natCast,Nat.sqrt_eq,pow_two]
  have sign : ∃ k:Bool, (if k then (a.natAbs:ℤ) else -(a.natAbs:ℤ))=a := by
    by_cases z : 0≤a
    · exact ⟨true,by simp [Int.natCast_natAbs,abs_of_nonneg z]⟩
    · exact ⟨false,by simp [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge z)]⟩
  obtain ⟨k,hk⟩ := sign
  have fin := terminal k ⟨_,ca⟩ ⟨_,cb⟩ u.den_pos
  dsimp only at fin
  rw [hk] at fin
  exact fin sq

/-- Halving on the integral model, transported to its weighted coordinates. -/
theorem integral_no_points_of_halving (half : ∀ x y:ℚ, y^2=x^3+98*x^2+2401*x+16807 →
    ∃ u v:ℚ, v^2=u^3+98*u^2+2401*u+16807 ∧
    x*(4*(u^3+98*u^2+2401*u+16807))=u^4-4802*u^2-134456*u-823543)
    (x y:ℚ) : y^2≠x^3+98*x^2+2401*x+16807 := by
  intro h
  apply no_points_of_halving _ (x/49) (y/343) (by linear_combination (1/16807:ℚ)*h)
  intro a b eq
  obtain ⟨u,v,uv,du⟩ := half (49*a) (343*b) (by linear_combination 16807*eq)
  exact ⟨u/49,v/343,by linear_combination (1/16807:ℚ)*uv,
    by linear_combination (1/823543:ℚ)*du⟩

end BealLayers.SepticCycloHeight

namespace BealLayers.PhiSeven

def form {R : Type*} [CommRing R] (x y : R) :=
  x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6

theorem seventh_cyclotomic_seven_square {x y z:ℚ} (h : form x y=7*z^2) : x=y := by
  by_contra hxy
  have h0 : x-y≠0 := sub_ne_zero.mpr hxy
  let d := x-y
  let P := 49*x*y/d^2
  let Q := 343*z/d^3
  have curve : Q^2=P^3+98*P^2+2401*P+16807 := by
    dsimp [P,Q,d]; field_simp [h0]
    dsimp [form] at h
    linear_combination -16807*h
  exact BealLayers.SepticCycloHeight.integral_no_points_of_halving
    BealLayers.SepticDescent.second_septic_halving P Q curve

theorem int_seventh_cyclotomic_seven_square {x y z:ℤ} (h : form x y=7*z^2) : x=y := by
  have hp : form (x:ℚ) (y:ℚ)=7*(z:ℚ)^2 := by
    dsimp [form] at h ⊢; exact_mod_cast h
  exact_mod_cast seventh_cyclotomic_seven_square hp

private theorem form_nonneg (x y : ℤ) : 0≤form x y := by
  have e : 2*form x y=x^6+y^6+(x+y)^2*(x^4+x^2*y^2+y^4) := by dsimp [form]; ring
  have h : 0≤x^6+y^6+(x+y)^2*(x^4+x^2*y^2+y^4) := by positivity
  omega

private def cofactor (x d : ℤ) :=
  x^6-21*x^5*d+245*x^4*d^2-1715*x^3*d^3+7203*x^2*d^4-16807*x*d^5+16807*d^6

private theorem form_split (x d:ℤ) : form x (x-7*d)=7*cofactor x d := by dsimp [form,cofactor]; ring

private theorem ramified_form_square {x y b : ℤ} {j : ℕ} (cop : IsCoprime x y) (ram : (7:ℤ)∣x-y)
    (eqn : 2^j*(x^7-y^7)=b^2) : ∃ z:ℤ, form x y=7*z^2 := by
  obtain ⟨d,hd⟩ := ram
  have ye : y=x-7*d := by omega
  have f := form_split x d
  rw [←ye] at f
  have fac : (2^j*d)*cofactor x d*49=b^2 := by
    have e : (x-y)*form x y = x^7-y^7 := by dsimp [form]; ring
    rw [←eqn,←e,hd,f]; ring
  have dv : (7:ℤ)∣b^2 := ⟨7*(2^j*d)*cofactor x d,by rw [←fac]; ring⟩
  obtain ⟨v,hv⟩ := (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)).dvd_of_dvd_pow dv
  have square : (2^j*d)*cofactor x d=v^2 := by rw [hv] at fac; norm_num at fac; nlinarith only [fac]
  have dx : IsCoprime d x := by
    obtain ⟨u,w,h⟩ := cop
    exact ⟨-7*w,u+w,by rw [ye] at h; linear_combination h⟩
  have cg : IsCoprime d (cofactor x d) := by
    obtain ⟨u,v,uv⟩ := dx.pow_right (n:=6)
    refine ⟨u-v*(-21*x^5+245*x^4*d-1715*x^3*d^2+7203*x^2*d^3-16807*x*d^4+16807*d^5),v,?_⟩
    dsimp [cofactor]; linear_combination uv
  have two : IsCoprime (2:ℤ) (cofactor x d) := by
    rcases Int.even_or_odd (cofactor x d) with even|odd
    · obtain ⟨g,hg⟩ := even_iff_two_dvd.mp even
      rw [hg] at f
      have ff := congrArg (fun a:ℤ => (a:ZMod 2)) f
      dsimp [form] at ff; push_cast at ff
      have zero : form (x:ZMod 2) (y:ZMod 2)=0 := by
        dsimp [form]; rw [ff,show (2:ZMod 2)=0 by decide]; ring
      obtain ⟨zx,zy⟩ := (by decide : ∀ x y:ZMod 2, form x y=0 → x=0 ∧ y=0) _ _ zero
      exact False.elim ((by decide : ¬IsUnit (2:ℤ)) (cop.isUnit_of_dvd'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zx) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zy)))
    · obtain ⟨k,hk⟩ := odd
      exact ⟨-k,1,by omega⟩
  have both : IsCoprime (2^j*d) (cofactor x d) := two.pow_left.mul_left cg
  obtain ⟨z,hz|hz⟩ := Int.sq_of_isCoprime both.symm ((mul_comm ..).trans square)
  · exact ⟨z,by rw [f,hz]⟩
  · have non := form_nonneg x y
    exact ⟨z,by nlinarith only [hz,non,f,sq_nonneg z]⟩

theorem ramified_seventh_square_twopower {j:ℕ} {x y b:ℤ} (cop : IsCoprime x y)
    (ram : (7:ℤ)∣x-y) (h : 2^j*(x^7-y^7)=b^2) : x=y := by
  obtain ⟨z,hz⟩ := ramified_form_square cop ram h
  exact int_seventh_cyclotomic_seven_square hz

/-- When the two primitive seventh-power bases coincide modulo seven, their
difference cannot be a nonzero square. -/
theorem ramified_seventh_difference {x y b : ℤ} (cop : IsCoprime x y)
    (ram : (7:ℤ)∣x-y) (bn : b≠0) : x^7-y^7≠b^2 := by
  intro eqn
  have eq := ramified_seventh_square_twopower (j:=0) cop ram (by simpa using eqn)
  rw [eq,sub_self] at eqn
  exact (pow_ne_zero 2 bn) eqn.symm

theorem ramified_seventh_sum {x y b : ℤ} (cop : IsCoprime x y)
    (ram : (7:ℤ)∣x+y) (bn : b≠0) : x^7+y^7≠b^2 := by
  simpa only [Odd.neg_pow (show Odd 7 by decide),sub_neg_eq_add] using ramified_seventh_difference (x:=x) (y:=-y)
    cop.neg_right (by simpa using ram) bn

end BealLayers.PhiSeven

namespace BealLayers.PhiSeven

set_option maxHeartbeats 800000 in
theorem seventh_residue (u:ℕ) : (u:ZMod 49)^7=((u%7:ℕ):ZMod 49)^7 := by
  let a : ZMod 49 := ((u%7:ℕ):ZMod 49)
  let k : ZMod 49 := ((u/7:ℕ):ZMod 49)
  have us : (u:ZMod 49)=a+7*k := by
    have h := congrArg (fun n:ℕ => (n:ZMod 49)) (Nat.mod_add_div u 7).symm
    push_cast at h; exact h
  rw [us]
  change (a+7*k)^7=a^7
  calc (a+7*k)^7=a^7+49*(a^6*k+21*a^5*k^2+245*a^4*k^3+
         1715*a^3*k^4+7203*a^2*k^5+16807*a*k^6+16807*k^7) := by ring
       _=a^7 := by rw [show (49:ZMod 49)=0 by decide]; ring

/-- The even-output fourth-power difference forces a ramified seventh
difference, because −2 is a nonsquare modulo seven. -/
theorem even_fourth_difference_terminal {U V W:ℕ} (vp:0<V) (cop:W.Coprime U) :
    W^7≠U^14+256*V^14 := by
  intro h
  have red := congrArg (fun n:ℕ => (n:ZMod 49)) h
  push_cast at red
  rw [show 14=7*2 by decide,pow_mul,pow_mul,seventh_residue W,seventh_residue U,seventh_residue V] at red
  let i : Fin 7 := ⟨U%7,Nat.mod_lt _ (by decide)⟩
  let j : Fin 7 := ⟨V%7,Nat.mod_lt _ (by decide)⟩
  let k : Fin 7 := ⟨W%7,Nat.mod_lt _ (by decide)⟩
  have cert : ∀ i j k:Fin 7, (k.val:ZMod 49)^7=((i.val:ZMod 49)^7)^2+256*((j.val:ZMod 49)^7)^2 →
      j.val=0 ∧ k.val=i.val^2%7 := by decide +kernel
  have rc := cert i j k red
  have res : W%7=(U%7)^2%7 := rc.2
  have mW : ((W:ℤ):ZMod 7)=((U:ℤ):ZMod 7)^2 := by
    have eq := congrArg (fun t:ℕ => (t:ZMod 7)) res
    simpa using eq
  have ram : (7:ℤ)∣(W:ℤ)-(U:ℤ)^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr mW)
  apply ramified_seventh_difference (x:=(W:ℤ)) (y:=(U:ℤ)^2) (b:=16*(V:ℤ)^7) cop.isCoprime.pow_right ram (by positivity)
  have eqI : (W:ℤ)^7=(U:ℤ)^14+256*(V:ℤ)^14 := by exact_mod_cast h
  linear_combination eqI

end BealLayers.PhiSeven

namespace BealLayers.PhiSeven

theorem odd_fourth_difference_terminal {p q r:ℕ} (pp:0<p) (qp:0<q) (co:p.Coprime q) (ne:p≠q) :
    p^14+q^14≠2*r^7 := by
  intro eqn
  have rc {a b : ℕ} (cc : a.Coprime b) (e : a^14+b^14=2*r^7) : r.Coprime a := by
    by_contra no
    obtain ⟨s,hs,sr,sa⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have se : s∣a^14+b^14 := e ▸ dvd_mul_of_dvd_right (dvd_pow sr (by decide)) _
    have sb : s∣b := hs.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow sa (by decide : (14:ℕ)≠0))).mp
      (by simpa only [add_comm] using se : s∣b^14+a^14))
    exact (Nat.not_coprime_of_dvd_of_dvd hs.one_lt sa sb) cc
  have rev := (add_comm (q^14) (p^14)).trans eqn
  have cr := (rc co eqn).mul_right (rc co.symm rev)

  have er : (p:ℤ)^14+(q:ℤ)^14=2*(r:ℤ)^7 := by exact_mod_cast eqn
  have cc : IsCoprime (r:ℤ) ((p:ℤ)*(q:ℤ)) := by exact_mod_cast cr.isCoprime
  have red := congrArg (fun n:ℕ => (n:ZMod 49)) eqn
  push_cast at red
  rw [show 14=7*2 by decide,pow_mul,pow_mul,seventh_residue p,seventh_residue q,seventh_residue r] at red
  let i : Fin 7 := ⟨p%7,Nat.mod_lt _ (by decide)⟩
  let j : Fin 7 := ⟨q%7,Nat.mod_lt _ (by decide)⟩
  let k : Fin 7 := ⟨r%7,Nat.mod_lt _ (by decide)⟩
  have cert : ∀ i j k:Fin 7, ((i.val:ZMod 49)^7)^2+((j.val:ZMod 49)^7)^2=2*(k.val:ZMod 49)^7 →
      (k.val:ZMod 7)=(i.val:ZMod 7)*j.val ∨ (k.val:ZMod 7)= -((i.val:ZMod 7)*j.val) := by decide +kernel
  have sig : (r:ZMod 7)=(p:ZMod 7)*q ∨ (r:ZMod 7)= -((p:ZMod 7)*q) := by simpa [i,j,k] using cert i j k red
  rcases sig with pos|neg
  · have ram : (7:ℤ)∣(r:ℤ)-(p:ℤ)*q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr pos)
    have same := ramified_seventh_square_twopower (j:=1) cc ram
      (b:=(p:ℤ)^7-(q:ℤ)^7) (by linear_combination -er)
    have zs : ((p:ℤ)^7-(q:ℤ)^7)^2=0 := by rw [same] at er; linear_combination er
    have pe : (p:ℤ)^7=(q:ℤ)^7 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero zs)
    exact ne (by exact_mod_cast (Odd.pow_inj (by decide : Odd 7)).mp pe)
  · have ram : (7:ℤ)∣(r:ℤ)-(-((p:ℤ)*q)) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr neg)
    have same := ramified_seventh_square_twopower (j:=1) cc.neg_right ram
      (b:=(p:ℤ)^7+(q:ℤ)^7) (by linear_combination -er)
    have ppq : 0<(p:ℤ)*q := by positivity
    omega

end BealLayers.PhiSeven

namespace BealLayers.SepticDescent

private def traceU (u : O) : ℤ := -(u.a+u.b+u.c)

private def secondU (u : O) : ℤ := traceU (u*O.sigma u)

private theorem septic_symmetric_sums (u : O) (A D : ℤ)
    (hs : u^2=(A:O)-(D:O)^2*(⟨-1,1,0⟩:O)) :
    (traceU u)^2-2*secondU u=3*A ∧
      (secondU u)^2-2*traceU u*O.N u=3*A^2-7*D^4 ∧
      (O.N u)^2=A^3-7*A*D^4-7*D^6 := by
  let V := (A:O)-(D:O)^2*(⟨-1,1,0⟩:O)
  have h1 : (traceU u)^2-2*secondU u=traceU (u^2) := by
    simp [traceU,secondU,O.sigma,sq,mulCoord]; ring
  have h2 : (secondU u)^2-2*traceU u*O.N u=secondU (u^2) := by
    simp [traceU,secondU,O.sigma,O.N,normForm,sq,mulCoord]; ring
  have h3 : (O.N u)^2=O.N (u^2) := by rw [sq,sq,O.norm_multiply]
  rw [hs] at h1 h2 h3
  refine ⟨h1.trans ?_,h2.trans ?_,h3.trans ?_⟩
  · simp [traceU,sq,mulCoord]; ring
  · simp [secondU,traceU,O.sigma,sq,mulCoord]; ring
  · simp [O.N,normForm,sq,mulCoord]; ring

private theorem halving_from_symmetric_sums {a q r s : ℚ}
    (e1 : q^2-2*r=3*a) (e2 : r^2-2*q*s=3*a^2-7) (e3 : s^2=a^3-7*a-7) :
    ∃ u v : ℚ, v^2=u^3-7*u-7 ∧
      a*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49 := by
  let u := a+r
  let v := s-q*r
  have curve : v^2=u^3-7*u-7 := by
    dsimp [u,v]; linear_combination e3+r*e2+r^2*e1
  have tangent : 3*u^2-7= -2*q*v := by dsimp [u,v]; linear_combination -e2-2*r*e1
  have sum : q^2=a+2*u := by dsimp [u]; linear_combination e1
  have dup : (3*u^2-7)^2=4*(a+2*u)*(u^3-7*u-7) := by
    calc _ = 4*q^2*v^2 := by rw [tangent]; ring
         _ = _ := by rw [curve,sum]
  exact ⟨u,v,curve,by linear_combination -dup⟩

/-- A square root in the real cubic field gives a rational half point on
the septic descent elliptic curve, with the duplication identity written
homogeneously so that it also applies at zeros of its denominator. -/
theorem septic_rational_halving {A D : ℤ} {U : O} (D0 : D≠0)
    (hs : U^2=(A:O)-(D:O)^2*(⟨-1,1,0⟩:O)) :
    ∃ u v : ℚ, v^2=u^3-7*u-7 ∧
      ((A:ℚ)/(D:ℚ)^2)*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49 := by
  obtain ⟨s1,s2,s3⟩ := septic_symmetric_sums U A D hs
  let q : ℚ := traceU U
  let r : ℚ := secondU U
  let s : ℚ := O.N U
  have e1 : q^2-2*r=3*(A:ℚ) := by dsimp only [q,r]; exact_mod_cast s1
  have e2 : r^2-2*q*s=3*(A:ℚ)^2-7*(D:ℚ)^4 := by dsimp only [q,r,s]; exact_mod_cast s2
  have e3 : s^2=(A:ℚ)^3-7*A*(D:ℚ)^4-7*(D:ℚ)^6 := by dsimp only [s]; exact_mod_cast s3
  have dn : (D:ℚ)≠0 := by exact_mod_cast D0
  apply halving_from_symmetric_sums (q:=q/D) (r:=r/(D:ℚ)^2) (s:=s/(D:ℚ)^3)
  · field_simp; linear_combination e1
  · field_simp; linear_combination e2
  · field_simp; linear_combination e3

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent

/-- A rational point on a short integral Weierstrass equation has primitive
integral numerator, square denominator and the corresponding integral ordinate. -/
theorem primitive_short_weierstrass_coordinates {s t:ℤ} {x y:ℚ}
    (h:y^2=x^3+(s:ℚ)*x+t) : ∃ A D B:ℤ, D≠0 ∧ IsCoprime A D ∧
      B^2=A^3+s*A*D^4+t*D^6 ∧ x=(A:ℚ)/(D:ℚ)^2 ∧ y=(B:ℚ)/(D:ℚ)^3 := by
  let a:=x.num
  let q:ℤ:=x.den
  let F:=a^3+s*a*q^2+t*q^3
  have qp : 0<q := by dsimp [q]; exact_mod_cast x.den_pos
  have q0 : (q:ℚ)≠0 := by exact_mod_cast qp.ne'
  have rep : x=(a:ℚ)/q := x.num_div_den.symm
  have aq : IsCoprime a q := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,q] using x.reduced)
  have qf : IsCoprime q F := by
    obtain ⟨u,v,uv⟩ := aq.symm.pow_right (n:=3)
    exact ⟨u-v*(s*a*q+t*q^2),v,by dsimp [F]; linear_combination uv⟩
  have fvalue : y^2*(q:ℚ)^3=(F:ℚ) := by
    rw [rep] at h
    dsimp [F]; push_cast
    field_simp [q0] at h
    linear_combination h
  obtain ⟨k,hk⟩ := RationalTwoDescent.integer_square (z:=y*q^2) (n:=q*F)
    (by push_cast; linear_combination (q:ℚ)*fvalue)
  obtain ⟨d,ed⟩ := Int.sq_of_isCoprime qf hk.symm
  have dq : q=d^2 := by rcases ed with h|h <;> nlinarith only [qp,h,sq_nonneg d]
  have dn : d≠0 := by intro z; simp [dq,z] at qp
  have dq0 : (d:ℚ)≠0 := by exact_mod_cast dn
  have xd : x=(a:ℚ)/(d:ℚ)^2 := by simpa [dq] using rep
  have fy : (y*(d:ℚ)^3)^2=(F:ℚ) := by rw [dq] at fvalue; push_cast at fvalue; linear_combination fvalue
  obtain ⟨b,hb⟩ := RationalTwoDescent.integer_square fy
  have signed : ∃ B:ℤ, B^2=F ∧ (B:ℚ)=y*(d:ℚ)^3 := by
    have sqr : (b:ℚ)^2=(y*(d:ℚ)^3)^2 := fy ▸ (by exact_mod_cast hb)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with pos|neg
    · exact ⟨b,hb,pos⟩
    · exact ⟨-b,by simpa using hb,by push_cast; linear_combination -neg⟩
  obtain ⟨B,BF,By⟩ := signed
  exact ⟨a,d,B,dn,aq.of_isCoprime_of_dvd_right (dq ▸ dvd_pow_self _ (by decide)),
    by dsimp [F] at BF; rw [dq] at BF; linear_combination BF,xd,
    (eq_div_iff (pow_ne_zero _ dq0)).mpr By.symm⟩

theorem septic_integral_coordinates {x y:ℚ} (h:y^2=x^3-7*x-7) :
    ∃ A D B:ℤ, D≠0 ∧ IsCoprime A D ∧ B^2=A^3-7*A*D^4-7*D^6 ∧ x=(A:ℚ)/(D:ℚ)^2 := by
  obtain ⟨A,D,B,dn,co,BF,X,_⟩ := primitive_short_weierstrass_coordinates (s:=-7) (t:=-7) (x:=x) (y:=y)
    (by norm_num; linear_combination h)
  exact ⟨A,D,B,dn,co,by linear_combination BF,X⟩

end BealLayers.SepticDescent

/-! Primitive two-square layers with odd perfect-power norm are
actual odd powers in the Gaussian integers. -/

namespace BealLayers.GaussianPowers

private def I : GaussianInt := ⟨0,1⟩

private theorem unit_fourth {u : GaussianInt} (hu : IsUnit u) : u^4=1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) u).mpr hu
  rcases u with ⟨r,s⟩
  change r*r-(-1)*s*s=1 at hn
  have ⟨rl,rh⟩ : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg s]
  have ⟨sl,sh⟩ : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith [sq_nonneg r]
  interval_cases r <;> interval_cases s <;> first | decide | norm_num at hn

/-- For every odd exponent, both coordinates of the marked primitive
point are the coordinates of one and the same Gaussian power. -/
theorem extract_odd_power {a b c n : ℕ} (co : a.Coprime b) (oc : Odd c) (on : Odd n)
    (eqn : a^2+b^2=c^n) : ∃ w : GaussianInt, w^n=(⟨(a:ℤ),(b:ℤ)⟩:GaussianInt) := by
  let G : GaussianInt := ⟨a,b⟩
  have su : G+star G=2*(a:GaussianInt) := by ext <;> simp [G] <;> ring
  have df : (G-star G)*(-I)=2*(b:GaussianInt) := by ext <;> simp [G,I] <;> ring
  have norm : G*star G=(c:GaussianInt)^n := by
    rw [← Nat.cast_pow,← eqn]
    ext <;> simp [G,pow_two] <;> ring
  have cp : IsRelPrime G (star G) := by
    intro d d1 d2
    have da : d∣2*(a:GaussianInt) := su ▸ dvd_add d1 d2
    have db : d∣2*(b:GaussianInt) := df ▸ dvd_mul_of_dvd_left (dvd_sub d1 d2) _
    obtain ⟨U,V,bez⟩ : IsCoprime (a:GaussianInt) b := co.cast
    have dd : d∣2 := by
      convert dvd_add (dvd_mul_of_dvd_right da U) (dvd_mul_of_dvd_right db V) using 1
      linear_combination -2*bez
    have d3 : d∣(c:GaussianInt)^n := norm ▸ dvd_mul_of_dvd_left d1 _
    have cpo : (2:ℕ).Coprime c := Nat.prime_two.coprime_iff_not_dvd.mpr oc.not_two_dvd_nat
    exact (show IsCoprime (2:GaussianInt) ((c:GaussianInt)^n) from
      (show IsCoprime (2:GaussianInt) c from cpo.cast).pow_right).isUnit_of_dvd' dd d3
  letI := UniqueFactorizationMonoid.toGCDMonoid GaussianInt
  obtain ⟨r,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cp) norm
  obtain ⟨j,nj⟩ := on
  have nn : n*n=4*(j^2+j)+1 := by rw [nj]; ring
  refine ⟨r*(u:GaussianInt)^n,?_⟩
  rw [mul_pow,←pow_mul,nn,pow_add,pow_mul,unit_fourth u.isUnit,one_pow,pow_one,one_mul,hu]

end BealLayers.GaussianPowers

namespace BealLayers.QuarticQuintic

private def quinticFactor (s t : ℤ) := s^4-10*s^2*t^2+5*t^4

private theorem factor_coprime {s t : ℤ} (co : IsCoprime s t) (s5 : ¬5∣s) : IsCoprime s (quinticFactor s t) := by
  have c5 : IsCoprime s 5 := Int.isCoprime_iff_nat_coprime.mpr (Nat.Coprime.symm
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (fun h => s5 (Int.natAbs_dvd_natAbs.mp h))))
  have base : IsCoprime s (5*t^4) := c5.mul_right co.pow_right
  rw [show quinticFactor s t=5*t^4+s*(s^3-10*s*t^2) by dsimp [quinticFactor]; ring]
  exact base.add_mul_left_right _

private theorem even_coeff_forces_five {s t y : ℤ} (co : IsCoprime s t) (so : Odd s) (te : Even t)
    (eqn : y^2=t*quinticFactor t s) : 5∣t := by
  by_contra no
  have cop := factor_coprime co.symm no
  obtain ⟨v,vv⟩ := Int.sq_of_isCoprime cop.symm (by simpa only [mul_comm] using eqn.symm)
  obtain ⟨r,hr⟩ := so
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp te
  have loc : ∀ r k : ZMod 8, (2*k)^4-10*(2*k)^2*(2*r+1)^2+5*(2*r+1)^4=5 := by decide
  have ex : ∀ v : ZMod 8, (5:ZMod 8)≠v^2 ∧ (5:ZMod 8)≠ -v^2 := by decide
  rcases vv with vv|vv <;> dsimp [quinticFactor] at vv <;> rw [hr,hk] at vv <;>
    have ht := congrArg (fun n : ℤ => (n:ZMod 8)) vv <;> push_cast at ht <;> rw [loc] at ht
  · exact (ex v).1 ht
  · exact (ex v).2 ht

private theorem ordered_quintic_cover {x y s t : ℤ} (xn : x≠0) (yn : y≠0) (co : IsCoprime s t)
    (so : Odd s) (te : Even t) (es : x^2=s*quinticFactor s t) (et : y^2=t*quinticFactor t s) :
    ∃ m n v : ℤ, m≠0 ∧ n≠0 ∧ IsCoprime m n ∧ Odd m ∧ Even n ∧ 5∣n ∧
      v^2=m^4-10*m^2*n^2+5*n^4 := by
  have five := even_coeff_forces_five co so te et
  have s5 : ¬5∣s := fun h => (by decide : ¬IsUnit (5:ℤ)) (co.isUnit_of_dvd' h five)
  have cop := factor_coprime co s5
  obtain ⟨v,vv⟩ := Int.sq_of_isCoprime cop.symm (by simpa only [mul_comm] using es.symm)
  have s0 : s≠0 := by rintro rfl; simp_all
  have t0 : t≠0 := by rintro rfl; simp_all
  refine ⟨s,t,v,s0,t0,co,so,te,five,?_⟩
  rcases vv with vv|vv
  · exact vv.symm
  · obtain ⟨r,hr⟩ := so
    obtain ⟨k,hk⟩ := even_iff_two_dvd.mp te
    dsimp [quinticFactor] at vv
    rw [hr,hk] at vv
    have ee := congrArg (fun n : ℤ => (n:ZMod 8)) vv
    push_cast at ee
    rw [(by decide : ∀ r k : ZMod 8, (2*r+1)^4-10*(2*r+1)^2*(2*k)^2+5*(2*k)^4=1)] at ee
    exact False.elim ((by decide : ∀ z : ZMod 8, (1:ZMod 8)≠ -z^2) _ ee)

theorem fifth_power_quartic_cover {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b)
    (eqn : a^4+b^4=c^5) : ∃ m n v : ℤ, m≠0 ∧ n≠0 ∧ IsCoprime m n ∧ Odd m ∧ Even n ∧ 5∣n ∧
      v^2=m^4-10*m^2*n^2+5*n^4 := by
  have oc : Odd c := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have elim {a b : ℕ} (o : Odd a) (eq : a^4+b^4=c^5) : False := by
      obtain ⟨u,hu⟩ := o
      have zz := congrArg (fun n:ℕ => (n:ZMod 4)) eq
      rw [hu,hk] at zz; push_cast at zz
      exact (by decide : ∀ u b k : ZMod 4, (2*u+1)^4+b^4≠(k+k)^5) _ _ _ zz
    have ae := (Nat.even_or_odd a).resolve_right (fun ao => elim ao eqn)
    have be := (Nat.even_or_odd b).resolve_right (fun bo => elim bo ((add_comm ..).trans eqn))
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (even_iff_two_dvd.mp ae) (even_iff_two_dvd.mp be)) co
  obtain ⟨w,hw⟩ := GaussianPowers.extract_odd_power (a:=a^2) (b:=b^2) (co.pow 2 2) oc
    (by decide : Odd 5) (by simpa [←pow_mul] using eqn)
  have wr := congrArg Zsqrtd.re hw
  have wi := congrArg Zsqrtd.im hw
  change (w^5).re=((a^2:ℕ):ℤ) at wr
  change (w^5).im=((b^2:ℕ):ℤ) at wi
  simp [pow_succ] at wr wi
  have ar : (a:ℤ)^2=w.re*quinticFactor w.re w.im := by dsimp [quinticFactor]; linear_combination -wr
  have br : (b:ℤ)^2=w.im*quinticFactor w.im w.re := by dsimp [quinticFactor]; linear_combination -wi
  have ic : IsCoprime ((a:ℤ)^2) ((b:ℤ)^2) := co.isCoprime.pow_left.pow_right
  rw [ar,br] at ic
  have st := ic.of_mul_left_left.of_mul_right_left
  have opposite : (Odd w.re ∧ Even w.im) ∨ (Odd w.im ∧ Even w.re) := by
    rcases Int.even_or_odd w.re with er|rr <;> rcases Int.even_or_odd w.im with ei|ri
    · exact False.elim ((by decide : ¬IsUnit (2:ℤ)) (st.isUnit_of_dvd' (even_iff_two_dvd.mp er) (even_iff_two_dvd.mp ei)))
    · exact Or.inr ⟨ri,er⟩
    · exact Or.inl ⟨rr,ei⟩
    · obtain ⟨r,hr⟩ := rr
      obtain ⟨s,hs⟩ := ri
      have even_of {a : ℕ} {s t : ℤ} (u v : ℤ) (su : s=2*u+1) (tv : t=2*v+1)
          (e : (a:ℤ)^2=s*quinticFactor s t) : 2∣a := by
        have ee := congrArg (fun n:ℤ => (n:ZMod 2)) e
        dsimp [quinticFactor] at ee
        rw [su,tv] at ee; push_cast at ee
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        exact (by decide : ∀ a u v : ZMod 2, a^2=(2*u+1)*((2*u+1)^4-10*(2*u+1)^2*(2*v+1)^2+5*(2*v+1)^4) → a=0) _ _ _ ee
      exact False.elim ((Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2)
        (even_of r s hr hs ar) (even_of s r hs hr br)) co)
  have a0 : (a:ℤ)≠0 := by exact_mod_cast ap.ne'
  have b0 : (b:ℤ)≠0 := by exact_mod_cast bp.ne'
  rcases opposite with ⟨so,te⟩|⟨so,te⟩
  · exact ordered_quintic_cover a0 b0 st so te ar br
  · exact ordered_quintic_cover b0 a0 st.symm so te br ar

end BealLayers.QuarticQuintic

namespace BealLayers.QuarticSeptic

def septicFactor {R : Type*} [CommRing R] (s t : R) :=
  s^6-21*s^4*t^2+35*s^2*t^4-7*t^6

private theorem septic_coprime {s t : ℤ} (cop : IsCoprime s t) (s7 : ¬(7:ℤ)∣s) :
    IsCoprime s (septicFactor s t) := by
  have c7 : IsCoprime 7 s := (show Prime (7:ℤ) by norm_num).coprime_iff_not_dvd.mpr s7
  have base := c7.symm.neg_right.mul_right (cop.pow_right (n:=6))
  rw [show septicFactor s t=(-7)*t^6+s*(s^5-21*s^3*t^2+35*s*t^4) by dsimp [septicFactor]; ring]
  exact base.add_mul_left_right _

private theorem positive_square {s t v : ℤ} (cop : IsCoprime s t)
    (sq : septicFactor s t=v^2 ∨ septicFactor s t= -v^2) : septicFactor s t=v^2 := by
  rcases sq with yes|bad
  · exact yes
  exfalso
  have red := congrArg (fun n:ℤ => (n:ZMod 16)) bad
  dsimp [septicFactor] at red; push_cast at red
  let f : ZMod 16 →+* ZMod 2 := ZMod.castHom (by decide : 2∣16) _
  have local' : ∀ s t v : ZMod 16, septicFactor s t= -v^2 → f s=0 ∧ f t=0 := by decide +kernel
  have pair := local' _ _ _ red
  simp only [map_intCast] at pair
  exact (by decide : ¬IsUnit (2:ℤ)) (cop.isUnit_of_dvd'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp pair.1) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp pair.2))

private theorem septic_parameter {s t a : ℤ} (t0 : t≠0) (co : IsCoprime s t) (s7 : ¬(7:ℤ)∣s)
    (e : a^2=s*septicFactor s t ∨ a^2= (-s)*septicFactor s t) :
    ∃ x y : ℚ, y^2=x^6-21*x^4+35*x^2-7 := by
  have cp := septic_coprime co s7
  have roots : ∃ v : ℤ, septicFactor s t=v^2 ∨ septicFactor s t= -v^2 := by
    rcases e with e|e
    · exact Int.sq_of_isCoprime cp.symm (by rw [mul_comm]; exact e.symm)
    · exact Int.sq_of_isCoprime cp.neg_left.symm (by rw [mul_comm]; exact e.symm)
  obtain ⟨v,vv⟩ := roots
  have ev := positive_square co vv
  have qeq : (s:ℚ)^6-21*(s:ℚ)^4*(t:ℚ)^2+35*(s:ℚ)^2*(t:ℚ)^4-7*(t:ℚ)^6=(v:ℚ)^2 := by
    dsimp [septicFactor] at ev; exact_mod_cast ev
  refine ⟨(s:ℚ)/t,(v:ℚ)/(t:ℚ)^3,?_⟩
  have tn : (t:ℚ)≠0 := by exact_mod_cast t0
  field_simp [tn]
  linear_combination -qeq

theorem seventh_power_sextic_cover {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b)
    (eqn : a^4+b^4=c^7) : ∃ x y : ℚ, y^2=x^6-21*x^4+35*x^2-7 := by
  have oc : Odd c := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have elim {a b : ℕ} (o : Odd a) (eq : a^4+b^4=c^7) : False := by
      obtain ⟨u,hu⟩ := o
      have zz := congrArg (fun n:ℕ => (n:ZMod 4)) eq
      rw [hu,hk] at zz; push_cast at zz
      exact (by decide : ∀ u b k : ZMod 4, (2*u+1)^4+b^4≠(k+k)^7) _ _ _ zz
    have ae := (Nat.even_or_odd a).resolve_right (fun ao => elim ao eqn)
    have be := (Nat.even_or_odd b).resolve_right (fun bo => elim bo ((add_comm ..).trans eqn))
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (even_iff_two_dvd.mp ae) (even_iff_two_dvd.mp be)) co
  obtain ⟨w,hw⟩ := GaussianPowers.extract_odd_power (a:=a^2) (b:=b^2) (co.pow 2 2) oc
    (by decide : Odd 7) (by simpa [←pow_mul] using eqn)
  have wr := congrArg Zsqrtd.re hw
  have wi := congrArg Zsqrtd.im hw
  change (w^7).re=((a^2:ℕ):ℤ) at wr
  change (w^7).im=((b^2:ℕ):ℤ) at wi
  simp [pow_succ] at wr wi
  have ar : (a:ℤ)^2=w.re*septicFactor w.re w.im := by dsimp [septicFactor]; linear_combination -wr
  have br : (b:ℤ)^2=(-w.im)*septicFactor w.im w.re := by dsimp [septicFactor]; linear_combination -wi
  have ic : IsCoprime ((a:ℤ)^2) ((b:ℤ)^2) := co.isCoprime.pow_left.pow_right
  rw [ar,br] at ic
  have cg : IsCoprime w.re w.im := by simpa using (ic.of_mul_left_left.of_mul_right_left).neg_right
  have ar0 : w.re≠0 := by intro hh; rw [hh,zero_mul] at ar; exact pow_ne_zero 2 (by exact_mod_cast ap.ne') ar
  have bi0 : w.im≠0 := by intro hh; rw [hh,neg_zero,zero_mul] at br; exact pow_ne_zero 2 (by exact_mod_cast bp.ne') br
  by_cases sr : (7:ℤ)∣w.re
  · have si : ¬(7:ℤ)∣w.im := fun h => (by decide : ¬IsUnit (7:ℤ)) (cg.isUnit_of_dvd' sr h)
    exact septic_parameter ar0 cg.symm si (.inr br)
  · exact septic_parameter bi0 cg sr (.inl ar)

theorem seventh_power_elliptic_cover {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b)
    (eqn : a^4+b^4=c^7) : ∃ x y : ℚ, y^2=x^3-7*x-7 := by
  obtain ⟨s,t,eq⟩ := seventh_power_sextic_cover ap bp co eqn
  exact ⟨(s^2-7)/4,t/8,by linear_combination eq/64⟩

end BealLayers.QuarticSeptic

namespace BealLayers.SepticDescent

/-- The only surviving square class in the real cubic order is the identity. -/
theorem septic_integral_square {A D B : ℤ} (dn : D≠0) (co : IsCoprime A D)
    (eqn : B^2=A^3-7*A*D^4-7*D^6) : ∃ w:O, w^2=(A:O)-(D:O)^2*theta := by
  obtain ⟨w,h|h|h|h⟩ := septic_four_square_classes co eqn
  · exact ⟨w,h.symm⟩
  · exact False.elim (septic_real_square_class dn w h)
  · exact False.elim ((septic_exclude_two_unit_classes co eqn w).1 h)
  · exact False.elim ((septic_exclude_two_unit_classes co eqn w).2 h)

/-- The elliptic curve y² = x³ − 7x − 7 has no affine rational points. -/
theorem septic_elliptic_empty (x y:ℚ) : y^2≠x^3-7*x-7 := by
  apply BealLayers.SepticHeight.no_points_of_halving _ x y
  intro p q hp
  obtain ⟨A,D,B,dn,co,eqn,rfl⟩ := septic_integral_coordinates hp
  obtain ⟨w,hw⟩ := septic_integral_square dn co eqn
  exact septic_rational_halving dn hw

end BealLayers.SepticDescent

namespace BealLayers.QuarticSeptic

theorem primitive_fourth_sum_seventh {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b) :
    a^4+b^4≠c^7 := by
  intro eqn
  obtain ⟨x,y,h⟩ := seventh_power_elliptic_cover ap bp co eqn
  exact BealLayers.SepticDescent.septic_elliptic_empty x y h

theorem signed_fourth_sum_seventh {a b c : ℤ} (ap : a≠0) (bp : b≠0) (co : a.natAbs.Coprime b.natAbs) :
    a^4+b^4≠c^7 := by
  intro eqn
  apply primitive_fourth_sum_seventh (c:=c.natAbs) (Int.natAbs_pos.mpr ap) (Int.natAbs_pos.mpr bp) co
  have h := congrArg abs eqn
  rw [abs_of_nonneg (by positivity),abs_pow] at h
  exact_mod_cast (show (a.natAbs:ℤ)^4+(b.natAbs:ℤ)^4=(c.natAbs:ℤ)^7 by
    simpa only [Int.natCast_natAbs,Even.pow_abs (show Even 4 by decide)] using h)

end BealLayers.QuarticSeptic

namespace BealLayers.QuarticSeptic

theorem primitive_fourth_difference_no_seventh {a b c:ℕ} (bp:0<b) (cp:0<c)
    (co:a.Coprime b) : b^4+c^7≠a^4 := by
  intro h
  have lt : b<a := by
    by_contra! le
    have := Nat.pow_le_pow_left le 4
    have := pow_pos cp 7
    omega
  rcases Nat.even_or_odd c with ev|od
  · obtain ⟨u,v,w,_,vp,_,_,cu,e⟩ := FourthPowerParameters.even_difference_parameters
      (n:=7) (by decide) bp lt co ev h
    exact PhiSeven.even_fourth_difference_terminal vp cu e
  · obtain ⟨u,v,w,up,vp,_,uv,ne,e⟩ := FourthPowerParameters.odd_difference_parameters
      (n:=7) (by decide) bp lt co od h
    exact PhiSeven.odd_fourth_difference_terminal up vp uv ne e

theorem signed_fourth_pair_seventh {x y z:ℤ} (hx:x≠0) (hy:y≠0) (hz:z≠0)
    (co:x.natAbs.Coprime y.natAbs) : x^4+y^4≠z^7 ∧ x^4-y^4≠z^7 := by
  refine ⟨signed_fourth_sum_seventh hx hy co,?_⟩
  intro eqn
  have fourth (k:ℤ) : (k.natAbs:ℤ)^4=k^4 := by
    rw [Int.natCast_natAbs,show (4:ℕ)=2*2 from rfl,pow_mul,pow_mul,sq_abs]
  rw [←fourth x,←fourth y] at eqn
  have px:=Int.natAbs_pos.mpr hx
  have py:=Int.natAbs_pos.mpr hy
  have pz:=Int.natAbs_pos.mpr hz
  have sign : z=(z.natAbs:ℤ) ∨ z= -(z.natAbs:ℤ) := by omega
  rcases sign with h|h
  · rw [h] at eqn
    apply primitive_fourth_difference_no_seventh py pz co
    exact_mod_cast (show (y.natAbs:ℤ)^4+(z.natAbs:ℤ)^7=(x.natAbs:ℤ)^4 by linear_combination -eqn)
  · rw [h] at eqn
    apply primitive_fourth_difference_no_seventh px pz co.symm
    exact_mod_cast (show (x.natAbs:ℤ)^4+(z.natAbs:ℤ)^7=(y.natAbs:ℤ)^4 by linear_combination eqn)

end BealLayers.QuarticSeptic

namespace BealLayers.SepticKlein

private theorem no_klein_root (u:ℚ) : u^3-7*u+7≠0 := by
  intro eq
  let a := u.num
  let b : ℤ := u.den
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast u.den_ne_zero
  have eqZ : a^3-7*a*b^2+7*b^3=0 := by
    rw [ub] at eq
    field_simp [b0] at eq
    exact_mod_cast (show (a:ℚ)^3-7*a*(b:ℚ)^2+7*(b:ℚ)^3=0 by linear_combination eq)
  have em := congrArg (fun v:ℤ => (v:ZMod 2)) eqZ
  push_cast at em
  obtain ⟨aa,bb⟩ := (by decide : ∀ a b : ZMod 2, a^3-7*a*b^2+7*b^3=0 → a=0 ∧ b=0) a b em
  have pa := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp aa)
  have pb := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp bb)
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (by simpa [a] using pa)
    (by simpa [b] using pb)) u.reduced


private theorem elliptic_from_symmetric {p q r : ℚ} (pn : p≠0) (qn : q≠0) (rn : r≠0)
    (h : q^4+r*(p^5-5*p^3*q+p*q^2+7*p^2*r)=0) :
    ∃ X Y:ℚ, X≠0 ∧ Y^2=X*(X^2+21*X+112) := by
  let U := q/p^2
  let V := r/p^3
  have un : U≠0 := div_ne_zero qn (pow_ne_zero _ pn)
  have vn : V≠0 := div_ne_zero rn (pow_ne_zero _ pn)
  have F : U^4+(U^2-5*U+1)*V+7*V^2=0 := by
    dsimp [U,V]; field_simp [pn]; linear_combination h
  let X := -4*U^2/V
  let Y := X*(5-2/U)
  have xn : X≠0 := div_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ un)) vn
  refine ⟨X,Y,xn,sub_eq_zero.mp ?_⟩
  calc Y^2-X*(X^2+21*X+112)=64*U^2*(U^4+(U^2-5*U+1)*V+7*V^2)/V^3 := by
         dsimp only [Y,X]; field_simp [vn,un]; ring
       _=0 := by rw [F]; ring

/-- Elkies' cyclic quotient of the Klein quartic, in symmetric
coordinates. The two exceptional denominators are excluded over Q. -/
theorem klein_elliptic_cover {x y z : ℚ} (hn : x*y*z≠0) (hk : x^3*y+y^3*z+z^3*x=0) :
    ∃ X Y:ℚ, X≠0 ∧ Y^2=X*(X^2+21*X+112) := by
  let p := x+y+z
  let q := x*y+y*z+z*x
  let r := x*y*z
  have e : q^4+r*(p^5-5*p^3*q+p*q^2+7*p^2*r)=0 := by
    dsimp only [p,q,r]; linear_combination (x^3*z+z^3*y+y^3*x)*hk
  have xn : x≠0 := by intro z; simp [z] at hn
  have pn : p≠0 := by
    intro zero; rw [zero] at e
    have qz : q=0 := by simp at e; exact e
    have eq : x^2+y^2+z^2=p^2-2*q := by dsimp only [p,q]; ring
    rw [zero,qz] at eq
    nlinarith only [eq,sq_pos_of_ne_zero xn,sq_nonneg y,sq_nonneg z]
  have qn : q≠0 := by
    intro zero; rw [zero] at e
    have rr : p^3+7*r=0 := by
      have eq : r*p^2*(p^3+7*r)=0 := by linear_combination e
      exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero hn (pow_ne_zero _ pn))
    have rootX : x^3-p*x^2+q*x-r=0 := by dsimp only [p,q,r]; ring
    rw [zero] at rootX
    apply no_klein_root (p/x)
    field_simp [xn]
    linear_combination rr+7*rootX
  exact elliptic_from_symmetric pn qn hn e

end BealLayers.SepticKlein

namespace BealLayers.SepticKlein
open RationalTwoDescent

def EC (A B : ℤ) (x : ℚ) : Prop := x≠0 ∧ ∃ y:ℚ, y^2=x*(x^2+A*x+B)

private theorem primitive16 {m e : ℤ} (cop : IsRelPrime m e) :
    8*(m:ZMod 16)≠0 ∨ 8*(e:ZMod 16)≠0 := by
  have odd (k : ℤ) (h : Odd k) : 8*(k:ZMod 16)≠0 := by
    obtain ⟨j,hj⟩ := h; rw [hj]; push_cast
    intro h
    apply (by decide : (8:ZMod 16)≠0)
    calc (8:ZMod 16)=8*(2*(j:ZMod 16)+1)-16*(j:ZMod 16) := by ring
         _=0 := by rw [h,show (16:ZMod 16)=0 by decide]; ring
  rcases Int.even_or_odd m with me|mo
  · rcases Int.even_or_odd e with ee|eo
    · exact False.elim ((by decide : ¬IsUnit (2:ℤ)) (cop (even_iff_two_dvd.mp me) (even_iff_two_dvd.mp ee)))
    · exact Or.inr (odd e eo)
  · exact Or.inl (odd m mo)

private theorem excluded {m e z : ℤ} (cop : IsRelPrime m e) :
    z^2≠2*m^4+21*m^2*e^2+56*e^4 ∧ z^2≠14*m^4+21*m^2*e^2+8*e^4 ∧
    z^2≠(-1)*m^4+(-42)*m^2*e^2+7*e^4 ∧ z^2≠7*m^4+(-42)*m^2*e^2+(-1)*e^4 := by
  have finite : ∀ m e z : ZMod 16, 8*m≠0 ∨ 8*e≠0 →
      z^2≠2*m^4+21*m^2*e^2+56*e^4 ∧ z^2≠14*m^4+21*m^2*e^2+8*e^4 ∧
      z^2≠(-1)*m^4+(-42)*m^2*e^2+7*e^4 ∧ z^2≠7*m^4+(-42)*m^2*e^2+(-1)*e^4 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := finite m e z (primitive16 cop)
  refine ⟨?_,?_,?_,?_⟩ <;> intro eqn <;>
    have red := congrArg (fun k:ℤ => (k:ZMod 16)) eqn <;> push_cast at red <;>
    first | exact a red | exact b red | exact c red | exact d red

private theorem bound {d B:ℤ} (hb:B≠0) (db:d∣B) : d.natAbs≤B.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr db)

set_option maxHeartbeats 1500000 in
private theorem divisor112 {d:ℤ} (db:d∣112) (p:0<d) :
    ∃ k:ℤ, d=k^2 ∨ d=7*k^2 ∨ d=2*k^2 ∨ d=14*k^2 := by
  have bh := bound (by decide : (112:ℤ)≠0) db
  have cap : d≤112 := by omega
  interval_cases d <;> norm_num at db
  all_goals first | (refine ⟨1,?_⟩; decide) | (refine ⟨2,?_⟩; decide) | (refine ⟨4,?_⟩; decide)

theorem klein_first_classes {x:ℚ} (pt : EC 21 112 x) :
    (∃ r:ℚ, x=r^2) ∨ ∃ r:ℚ, x=7*r^2 := by
  obtain ⟨x0,y,hy⟩ := pt
  have pos : 0<x := by
    have qpos : 0<x^2+(21:ℤ)*x+112 := by change 0<x^2+21*x+112; nlinarith only [sq_nonneg (2*x+21)]
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (hy ▸ sq_nonneg _) qpos) (Ne.symm x0)
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (112:ℤ)≠0) hy
  have pd : 0<d := by
    have h : 0<(d:ℚ) := by
      by_contra! neg; rw [hr] at pos; exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg _))) pos
    exact_mod_cast h
  obtain ⟨k,h|h|h|h⟩ := divisor112 db pd
  · left; exact ⟨k*r,by rw [hr,h]; push_cast; ring⟩
  · right; exact ⟨k*r,by rw [hr,h]; push_cast; ring⟩
  · have hX : x=(2:ℤ)*((k:ℚ)*r)^2 := by rw [hr,h]; push_cast; ring
    obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy (by decide : (2:ℤ)*56=112) hX
    exact False.elim ((excluded co).1 eqn)
  · have hX : x=(14:ℤ)*((k:ℚ)*r)^2 := by rw [hr,h]; push_cast; ring
    obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy (by decide : (14:ℤ)*8=112) hX
    exact False.elim ((excluded co).2.1 eqn)

theorem klein_second_classes {x:ℚ} (pt : EC (-42) (-7) x) :
    (∃ r:ℚ, x=r^2) ∨ ∃ r:ℚ, x=(-7)*r^2 := by
  obtain ⟨x0,y,hy⟩ := pt
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (-7:ℤ)≠0) hy
  have b := bound (by decide : (-7:ℤ)≠0) db
  have lo : -7≤d := by omega
  have hi : d≤7 := by omega
  have divs : d=1 ∨ d= -7 ∨ d= -1 ∨ d=7 := by interval_cases d <;> first | decide | norm_num at db
  rcases divs with rfl|rfl|rfl|rfl
  · left; exact ⟨r,by simpa using hr⟩
  · right; exact ⟨r,by simpa using hr⟩
  · obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy (by decide : (-1:ℤ)*7= -7) hr
    exact False.elim ((excluded co).2.2.1 eqn)
  · obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy (by decide : (7:ℤ)*(-1)= -7) hr
    exact False.elim ((excluded co).2.2.2 eqn)

end BealLayers.SepticKlein

/-! The two rational 2-isogenies e↔e′, with the second curve rescaled
by 2 to keep both the numerator and height of a reduced point small. -/

namespace BealLayers.SepticKlein

def A : Bool → ℤ | true => 21 | false => -42
def B : Bool → ℤ | true => 112 | false => -7
def h : Bool → ℤ | true => 1 | false => 2

abbrev State := Bool × ℚ
def valid (P : State) := EC (A P.1) (B P.1) P.2
def mapX (i : Bool) (x : ℚ) := (x^2+A i*x+B i)/((h i:ℚ)^2*x)
def iso (P : State) : State := (!P.1,mapX P.1 P.2)
def tors (P : State) : State := (P.1,(B P.1:ℚ)/P.2)

theorem b_ne (i : Bool) : (B i:ℚ)≠0 := by cases i <;> norm_num [A,B,h]
private theorem h_pos (i : Bool) : (0:ℚ)<h i := by cases i <;> norm_num [A,B,h]
private theorem coeff_a (i : Bool) : (A (!i):ℚ)= -2*A i/(h i:ℚ)^2 := by cases i <;> norm_num [A,B,h]
private theorem coeff_b (i : Bool) : (B (!i):ℚ)=((A i:ℚ)^2-4*B i)/(h i:ℚ)^4 := by cases i <;> norm_num [A,B,h]
private theorem coeff_disc (i : Bool) : (A i:ℚ)^2-4*B i= (if i then -7 else 1792) := by cases i <;> norm_num [A,B,h]

theorem class_of_valid {i : Bool} {x : ℚ} (pt : valid (i,x)) :
    (∃ r:ℚ, x=r^2) ∨ ∃ r:ℚ, x=(if i then 7 else -7)*r^2 := by
  cases i
  · exact klein_second_classes pt
  · exact klein_first_classes pt

private theorem quad_nonzero (i : Bool) (x : ℚ) : x^2+A i*x+B i≠0 := by
  intro z
  have hs : IsSquare ((if i then -7 else 1792):ℚ) := ⟨2*x+A i,by linear_combination -4*z-coeff_disc i⟩
  cases i
  · exact (by norm_num : ¬IsSquare (1792:ℕ)) ((Rat.isSquare_natCast_iff (n:=1792)).mp hs)
  · obtain ⟨z,hz⟩ := hs; norm_num at hz; nlinarith only [hz,sq_nonneg z]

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
  refine ⟨div_ne_zero (b_ne i) x0,B i*y/x^2,?_⟩
  change _=(B i/x)*((B i/x)^2+A i*(B i/x)+B i)
  simp only [div_pow,mul_pow]; rw [hy]
  field_simp [x0]; ring

theorem iso_tors (P : State) (pt : valid P) : iso (tors P)=iso P := by
  obtain ⟨i,x⟩ := P
  have x0 : x≠0 := pt.1
  have b0 := b_ne i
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
  have r0 : r≠0 := by intro z; rw [z] at rq; exact (b_ne j) (by simpa using rq)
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
      cases i
      · refine ⟨1/q,?_⟩; rw [hq]; change -7/(-7*q^2)=(1/q)^2; field_simp
      · refine ⟨4/q,?_⟩; rw [hq]; change 112/(7*q^2)=(4/q)^2; field_simp; ring
    obtain ⟨u,hu⟩ := hx
    obtain ⟨R,hR,e⟩ := lift_square (tors_preserves pt) hu
    exact ⟨R,hR,Or.inr e⟩


private theorem double_identity {u:ℚ} (pt : valid (true,u)) :
    (iso (iso (true,u))).2*(4*(u*(u^2+21*u+112)))=(u^2-112)^2 := by
  have un : u≠0 := pt.1
  have nq := quad_nonzero true u
  change u^2+21*u+112≠0 at nq
  norm_num [iso,mapX,A,B,h]
  field_simp [un,nq]
  ring_nf
  field_simp [show 112+u*21+u^2≠0 by convert nq using 1; ring]; ring

theorem klein_twisted_halving (x y:ℚ) (x0 : x≠0) (pt : y^2=x*(x^2+21*x+112)) :
    ∃ u v:ℚ, u≠0 ∧ v^2=u*(u^2+21*u+112) ∧
      (x*(4*(u*(u^2+21*u+112)))=(u^2-112)^2 ∨
       (112/x)*(4*(u*(u^2+21*u+112)))=(u^2-112)^2) := by
  have px : valid (true,x) := ⟨x0,y,pt⟩
  obtain ⟨P,hP,h1⟩ := iso_lift (true,x) px
  obtain ⟨Q,hQ,h2⟩ := iso_lift P hP
  have it : iso (iso Q)=iso P := by
    rcases h2 with h|h
    · rw [h]
    · rw [h,iso_tors _ hP]
  have rep : iso (iso Q)=(true,x) ∨ iso (iso Q)=tors (true,x) := it ▸ h1
  obtain ⟨i,u⟩ := Q
  have ie : i=true := by
    rcases rep with h|h <;> simpa [iso,tors] using congrArg Prod.fst h
  subst i
  obtain ⟨v,hv⟩ := hQ.2
  refine ⟨u,v,hQ.1,hv,?_⟩
  have di := double_identity hQ
  rcases rep with h|h
  · left; rwa [h] at di
  · right; rwa [h] at di

end BealLayers.SepticKlein

namespace BealLayers.EllipticFortyNine

private def N (a b:ℤ) := (a^2-7*b^2)^2
private def D (a b:ℤ) := a*b*(4*a^2+21*a*b+28*b^2)
private def F (x:ℚ) := x*(4*x^2+21*x+28)
private def H (x:ℚ) := max x.num.natAbs x.den

private theorem common {a b g:ℤ} (cop : IsCoprime a b) (n : g∣N a b) (d : g∣D a b) : g∣343 := by
  have e1 : a^7=(336*a*b^2+168*a^2*b+a^3)*N a b+
      (-588*b^3+147*a*b^2+140*a^2*b-42*a^3)*D a b := by dsimp [N,D]; ring
  have e2 : 343*b^7=(7*b^3+168*a*b^2+48*a^2*b)*N a b+
      (-294*b^3+140*a*b^2+21*a^2*b-12*a^3)*D a b := by dsimp [N,D]; ring
  have aa : g∣a^7 := e1 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have bb : g∣343*b^7 := e2 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  obtain ⟨s,t,st⟩ := (cop.pow_left (m:=7)).pow_right (n:=7)
  have e : (343*s)*(a^7)+t*(343*b^7)=343 := by linear_combination 343*st
  exact e ▸ dvd_add (dvd_mul_of_dvd_right aa _) (dvd_mul_of_dvd_right bb _)

private theorem positive {x y:ℚ} (x0 : x≠0) (pt : y^2=F x) : 0<x := by
  have sq : 0<4*x^2+21*x+28 := by nlinarith only [sq_nonneg (8*x+21)]
  have fp : 0≤x*(4*x^2+21*x+28) := show 0≤F x from pt ▸ sq_nonneg y
  exact lt_of_le_of_ne ((mul_nonneg_iff_left_nonneg_of_pos sq).mp fp) x0.symm

private theorem arch {a b:ℤ} (ap : 0<a) (bp : 0<b) :
    (max a.natAbs b.natAbs)^4≤4*max (N a b).natAbs (D a b).natAbs := by
  let M := max |N a b| |D a b|
  have hN : N a b≤M := (le_abs_self _).trans (le_max_left ..)
  have hD : D a b≤M := (le_abs_self _).trans (le_max_right ..)
  have m0 : 0≤M := (sq_nonneg _ : 0≤N a b).trans hN
  have goal : (max a b)^4≤4*M := by
    rcases le_total a b with lo|hi
    · rw [max_eq_right lo]
      have e : b^2≤7*b^2-a^2 := by nlinarith only [pow_le_pow_left₀ ap.le lo 2,sq_nonneg b]
      have q := pow_le_pow_left₀ (sq_nonneg b) e 2
      dsimp [N] at hN
      nlinarith only [q,hN,m0]
    · rw [max_eq_left hi]
      rcases le_total a (4*b) with lo|large
      · have q := mul_le_mul_of_nonneg_right lo (pow_nonneg ap.le 3)
        dsimp [D] at hD
        nlinarith only [q,hD,m0,mul_nonneg (sq_nonneg a) (sq_nonneg b),
          mul_nonneg ap.le (pow_nonneg bp.le 3)]
      · have q := pow_le_pow_left₀ (by positivity : 0≤4*b) large 2
        have e : a^2≤2*(a^2-7*b^2) := by nlinarith only [q,sq_nonneg b]
        have p := pow_le_pow_left₀ (sq_nonneg a) e 2
        dsimp [N] at hN
        nlinarith only [p,hN]
  exact_mod_cast (show (max (a.natAbs:ℤ) (b.natAbs:ℤ))^4≤
    4*max ((N a b).natAbs:ℤ) ((D a b).natAbs:ℤ) by
      simpa only [M,Int.natCast_natAbs,abs_of_pos ap,abs_of_pos bp] using goal)

private theorem growth {x u v:ℚ} (u0 : u≠0) (pt : v^2=F u) (eq : x*F u=(u^2-7)^2) :
    H u^4≤1372*H x := by
  let a := u.num
  let b : ℤ := u.den
  have up := positive u0 pt
  have ap : 0<a := Rat.num_pos.mpr up
  have bp : 0<b := by dsimp [b]; exact_mod_cast u.den_pos
  have b0 : (b:ℚ)≠0 := by exact_mod_cast bp.ne'
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have de : (D a b:ℚ)=F u*(b:ℚ)^4 := by dsimp [D,F]; push_cast; rw [ub]; field_simp
  have dn : D a b≠0 := by dsimp [D]; positivity
  have val : x=(N a b:ℚ)/(D a b:ℚ) := by
    apply (eq_div_iff (by exact_mod_cast dn)).mpr
    rw [de,←mul_assoc,eq,ub]
    dsimp [N]; push_cast; field_simp
  obtain ⟨g,_,ng,dg⟩ := SepticHeight.reduced_scale dn val
  have gc := common (Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using u.reduced))
    (show g∣N a b from ⟨_,ng⟩) (show g∣D a b from ⟨_,dg⟩)
  have lim : g.natAbs≤343 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr gc)
  have bound := arch ap bp
  have fact : max (N a b).natAbs (D a b).natAbs=g.natAbs*H x := by
    rw [ng,dg,Int.natAbs_mul,Int.natAbs_mul,Nat.mul_max_mul_left]; rfl
  rw [fact] at bound
  exact bound.trans (by rw [←mul_assoc]; gcongr; omega)

private theorem translation {x : ℚ} (x0:x≠0) : H (7/x)≤7*H x := by
  have a0 : x.num≠0 := fun z => x0 (by rw [←x.num_div_den,z]; simp)
  have rep : (7:ℚ)/x=(((7:ℤ)*x.den:ℤ):ℚ)/x.num := by
    conv_lhs => rw [←x.num_div_den]
    push_cast; field_simp
  obtain ⟨g,g0,ng,dg⟩ := SepticHeight.reduced_scale a0 rep
  have gl : 1≤g.natAbs := Int.natAbs_pos.mpr g0
  have e : max (7*(x.den:ℤ)).natAbs x.num.natAbs=g.natAbs*H (7/x) := by
    rw [ng,dg,Int.natAbs_mul,Int.natAbs_mul,Nat.mul_max_mul_left]; rfl
  have le := Nat.le_mul_of_pos_left (H (7/x)) gl
  rw [←e,Int.natAbs_mul] at le
  exact le.trans (max_le (Nat.mul_le_mul_left 7 (le_max_right ..))
    ((le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by decide : 0<7))))

private def qform (a b:ℕ) := a*b*(4*a^2+21*a*b+28*b^2)

private theorem terminal : ∀ a b : Fin 22, 0<a.val → 0<b.val →
    (qform a.val b.val).sqrt^2≠qform a.val b.val := by decide +kernel

private theorem normalized_no_points
    (half : ∀ x y:ℚ, x≠0 → y^2=F x → ∃ u v:ℚ, u≠0 ∧ v^2=F u ∧
      (x*F u=(u^2-7)^2 ∨ (7/x)*F u=(u^2-7)^2))
    (x y:ℚ) (x0 : x≠0) : y^2≠F x := by
  intro eq
  classical
  let P := fun n:ℕ => ∃ x y:ℚ, x≠0 ∧ y^2=F x ∧ H x=n
  have someP : ∃ n, P n := ⟨_,x,y,x0,eq,rfl⟩
  obtain ⟨s,t,s0,st,h⟩ := Nat.find_spec someP
  obtain ⟨u,v,u0,uv,d⟩ := half s t s0 st
  have min := Nat.find_min' someP (show P (H u) from ⟨_,_,u0,uv,rfl⟩)
  rw [←h] at min
  have g : H u^4≤9604*H u := by
    rcases d with d|d
    · exact (growth u0 uv d).trans (Nat.mul_le_mul (by decide) min)
    · have t := (growth u0 uv d).trans (Nat.mul_le_mul_left _ (translation s0))
      rw [←mul_assoc] at t
      exact t.trans (Nat.mul_le_mul_left _ min)
  have cap : H u<22 := by
    by_contra! hl
    have h3 := Nat.pow_le_pow_left hl 3
    nlinarith only [g,Nat.mul_le_mul_right (H u) h3,hl]
  let a := u.num.natAbs
  let b := u.den
  have ap := Rat.num_pos.mpr (positive u0 uv)
  have av : (a:ℤ)=u.num := by dsimp [a]; rw [Int.natCast_natAbs,abs_of_pos ap]
  have base : u=(a:ℚ)/b := by rw [←u.num_div_den]; congr 1; exact_mod_cast av.symm
  have b0 : (b:ℚ)≠0 := by exact_mod_cast u.den_ne_zero
  have sq : IsSquare ((qform a b:ℕ):ℚ) := by
    refine ⟨v*b^2,?_⟩
    dsimp [F] at uv
    rw [base] at uv
    field_simp [b0] at uv
    dsimp [qform]; push_cast
    linear_combination -(b:ℚ)*uv
  obtain ⟨w,hw⟩ := Rat.isSquare_natCast_iff.mp sq
  have hsq : (qform a b).sqrt^2=qform a b := by rw [hw,Nat.sqrt_eq,pow_two]
  exact terminal ⟨a,(le_max_left ..).trans_lt cap⟩ ⟨b,(le_max_right ..).trans_lt cap⟩
    (Int.natAbs_pos.mpr ap.ne') u.den_pos hsq

/-- A twisted halving for every nonzero rational point on E49 forces the
point (0,0) to exhaust the affine rational locus. -/
theorem no_nonzero_E49_of_twisted_halving
    (half : ∀ x y:ℚ, x≠0 → y^2=x*(x^2+21*x+112) → ∃ u v:ℚ,
      u≠0 ∧ v^2=u*(u^2+21*u+112) ∧
      (x*(4*(u*(u^2+21*u+112)))=(u^2-112)^2 ∨
        (112/x)*(4*(u*(u^2+21*u+112)))=(u^2-112)^2))
    (x y:ℚ) (x0:x≠0) : y^2≠x*(x^2+21*x+112) := by
  intro eq
  apply normalized_no_points _ (x/4) (y/4) (div_ne_zero x0 (by decide))
    (by dsimp [F]; linear_combination (1/16:ℚ)*eq)
  intro a b a0 ab
  dsimp [F] at ab
  obtain ⟨u,v,u0,uv,d⟩ := half (4*a) (4*b) (mul_ne_zero (by decide) a0)
    (by linear_combination 16*ab)
  refine ⟨u/4,v/4,div_ne_zero u0 (by decide),by dsimp [F]; linear_combination (1/16:ℚ)*uv,?_⟩
  rcases d with dd|dd
  · exact Or.inl (by dsimp [F]; linear_combination (1/256:ℚ)*dd)
  · right
    dsimp [F]
    field_simp [a0] at dd ⊢
    linear_combination dd

end BealLayers.EllipticFortyNine

/-! The rational Klein quartic and Fermat's seventh exponent, following
Noam D. Elkies, *The Klein Quartic in Number Theory*, §§2.1 and 3.1–3.2,
in *The Eightfold Way*, MSRI Publications 35 (1999), pp. 67–75.
The elliptic descent and the finite height certificate are included. -/

namespace BealLayers.SepticKlein

theorem klein_elliptic_points (X Y : ℚ) (pt : Y^2=X*(X^2+21*X+112)) : X=0 ∧ Y=0 := by
  by_cases h : X=0
  · simp [h] at pt; exact ⟨h,pt⟩
  · exact False.elim (BealLayers.EllipticFortyNine.no_nonzero_E49_of_twisted_halving
      klein_twisted_halving X Y h pt)

theorem klein_quartic_rational_points {x y z:ℚ} (p : x^3*y+y^3*z+z^3*x=0) :
    (x=0 ∧ y=0) ∨ (y=0 ∧ z=0) ∨ (z=0 ∧ x=0) := by
  by_cases xn : x=0
  · rw [xn] at p
    rcases (by simpa using p : y=0 ∨ z=0) with yz|zz
    · exact Or.inl ⟨xn,yz⟩
    · exact Or.inr (Or.inr ⟨zz,xn⟩)
  by_cases yn : y=0
  · rw [yn] at p
    have zz : z=0 := by simpa [xn] using p
    exact Or.inr (Or.inl ⟨yn,zz⟩)
  have zn : z≠0 := by intro zz; simp [zz,xn,yn] at p
  obtain ⟨X,Y,n,h⟩ := klein_elliptic_cover (mul_ne_zero (mul_ne_zero xn yn) zn) p
  exact False.elim (n (klein_elliptic_points X Y h).1)

theorem fermat_seven_signed {a b c:ℚ} (an:a≠0) (bn:b≠0) (cn:c≠0) : a^7+b^7≠c^7 := by
  intro h
  have e : (a^3*(-c))^3*(b^3*a)+(b^3*a)^3*((-c)^3*b)+((-c)^3*b)^3*(a^3*(-c))=0 := by
    linear_combination -a^3*b^3*c^3*h
  rcases klein_quartic_rational_points e with hh|hh|hh <;> simp [an,bn,cn] at hh

theorem fermat_last_theorem_seven : FermatLastTheoremFor 7 := by
  intro a b c an bn cn h
  exact fermat_seven_signed (a:=(a:ℚ)) (b:=(b:ℚ)) (c:=(c:ℚ))
    (by exact_mod_cast an) (by exact_mod_cast bn) (by exact_mod_cast cn) (by exact_mod_cast h)

end BealLayers.SepticKlein

namespace BealLayers.SepticDescent
open UnitReduction

theorem totally_positive_septic_unit_square {e:O} (unit:IsUnit e)
    (e0:0<F.ev e) (e1:0<F.cycle.ev e) (e2:0<F.cycle.cycle.ev e) :
    ∃w:O, e=w^2 := by
  have np : 0<O.N e := by exact_mod_cast (show (0:ℝ)<O.N e by rw [norm_embeddings F]; positivity)
  have nu := O.norm_of_unit unit
  have nne : O.N e=1 := by omega
  obtain ⟨w,eq|eq|eq|eq⟩ := positive_unit_classes unit nne
  · exact ⟨w,eq⟩
  all_goals exfalso; obtain ⟨rl,ru,sl,su,tl,tu⟩ := limits
  · rw [eq,map_mul,map_mul,map_pow,ev_u1,ev_u2] at e0
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sq_nonneg _))) e0
  · rw [eq,map_mul,map_mul,map_pow,ev_u0,ev_u2] at e0
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sq_nonneg _))) e0
  · rw [eq,map_mul,map_mul,map_pow,ev_u0,ev_u1] at e1
    change 0<(1+F.s)*(1+F.t)*(F.cycle.ev w)^2 at e1
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sq_nonneg _))) e1

end BealLayers.SepticDescent

namespace BealLayers.SepticDescent.SquareTransfer
open UnitReduction

def zetaTrace : O := ⟨1,0,0⟩

def realFactor (x y:ℤ) : O :=
  (x:O)^2+zetaTrace*(x:O)*y+(y:O)^2

private def cyc (x y:ℤ) := x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6

private theorem seventh_split {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^7+y^7=z^2) :
    ∃ a b:ℤ,x+y=a^2 ∧ cyc x y=b^2 ∧ IsCoprime (7*(x*y)) (cyc x y) := by
  have un : ¬(7:ℤ)∣x+y := fun h => PhiSeven.ramified_seventh_sum cp h nz eq
  have cf : IsCoprime (7:ℤ) (x+y) := Int.isCoprime_iff_nat_coprime.mpr
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (fun h => un (Int.natAbs_dvd_natAbs.mp h)))
  have ly : IsCoprime (x+y) y := by obtain ⟨a,b,ab⟩ := cp;exact ⟨a,b-a,by linear_combination ab⟩
  have fc : IsCoprime (7:ℤ) (cyc x y) := by
    obtain ⟨a,b,ab⟩ := cf.pow_right (n:=6)
    exact ⟨a+b*x*y*(x^4+2*x^3*y+3*x^2*y^2+2*x*y^3+y^4),b,by dsimp [cyc];linear_combination ab⟩
  have lf : IsCoprime (x+y) (cyc x y) := by
    obtain ⟨a,b,ab⟩ := cf.symm.mul_right (ly.pow_right (n:=6))
    exact ⟨a-b*(x^5-2*x^4*y+3*x^3*y^2-4*x^2*y^3+5*x*y^4-6*y^5),b,by dsimp [cyc];linear_combination ab⟩
  have cx (a b:ℤ) (co:IsCoprime a b) : IsCoprime a (cyc a b) := by
    obtain ⟨s,t,st⟩ := co.pow_right (n:=6)
    exact ⟨s-t*(a^5-a^4*b+a^3*b^2-a^2*b^3+a*b^4-b^5),t,by dsimp [cyc];linear_combination st⟩
  have cy : IsCoprime y (cyc x y) := by convert cx y x cp.symm using 1;dsimp [cyc];ring
  have fac : (x+y)*cyc x y=z^2 := by dsimp [cyc];linear_combination eq
  obtain ⟨a,ha⟩ := Int.sq_of_isCoprime lf fac
  obtain ⟨b,hb⟩ := Int.sq_of_isCoprime lf.symm ((mul_comm ..).trans fac)
  have fp : 0≤cyc x y := by
    have e : 2*cyc x y=x^6+y^6+(x-y)^2*(x^4+x^2*y^2+y^4) := by dsimp [cyc];ring
    have h : 0≤x^6+y^6+(x-y)^2*(x^4+x^2*y^2+y^4) := by positivity
    omega
  have lp : 0≤x+y := by by_contra! n;exact (sq_pos_of_ne_zero nz).not_ge (fac ▸ mul_nonpos_of_nonpos_of_nonneg n.le fp)
  refine ⟨a,b,?_,?_,fc.mul_left ((cx x y cp).mul_left cy)⟩
  · rcases ha with h|h <;> nlinarith only [lp,h,sq_nonneg a]
  · rcases hb with h|h <;> nlinarith only [fp,h,sq_nonneg b]

private theorem real_norm (x y:ℤ) : O.N (realFactor x y)=cyc x y := by
  simp [O.N,normForm,realFactor,zetaTrace,cyc,sq,mulCoord];ring

private theorem seventh_factor_unit {x y:ℤ} {b:ℤ} (cop:IsCoprime (7*(x*y)) (cyc x y)) (sq:cyc x y=b^2) :
    ∃(e:Oˣ)(v:O),realFactor x y=(e:O)*v^2 := by
  let α:=realFactor x y
  have fac : α*(O.sigma α*O.sigma (O.sigma α))=(b:O)^2 := by
    rw [←mul_assoc,O.norm_product,real_norm,sq,Int.cast_pow]
  have cb := cop.map (Int.castRingHom O)
  have rel (u:O) (nn:O.N (zetaTrace-u)=7 ∨ O.N (zetaTrace-u)= -7) :
      IsRelPrime α ((x:O)^2+u*x*y+(y:O)^2) := by
    intro d da db
    have dF : d∣((cyc x y:ℤ):O) := by rw [←real_norm,←O.norm_product];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _
    have din : d∣(zetaTrace-u)*(x*y:O) := by
      convert dvd_sub da db using 1
      dsimp [α,realFactor];ring
    have xy : IsCoprime d (x*y:O) := by
      have cc : IsCoprime ((cyc x y:ℤ):O) (x*y:O) := by
        have c7 : IsCoprime (7*(x*y):O) ((cyc x y:ℤ):O) := by simpa using cb
        exact c7.of_mul_left_right.symm
      exact cc.of_isCoprime_of_dvd_left dF
    have du := xy.dvd_of_dvd_mul_right din
    have dn : d∣(O.N (zetaTrace-u):O) := O.norm_product _ ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left du _) _
    have d7 : d∣(7:O) := by rcases nn with h|h <;> simpa [h] using dn
    exact cb.isRelPrime (by simpa using dvd_mul_of_dvd_left d7 (x*y:O)) (by simpa using dF)
  have c1 : IsRelPrime α (O.sigma α) := by
    simpa [α,realFactor] using rel (O.sigma zetaTrace) (by decide)
  have c2 : IsRelPrime α (O.sigma (O.sigma α)) := by
    simpa [α,realFactor] using rel (O.sigma (O.sigma zetaTrace)) (by decide)
  let := UniqueFactorizationMonoid.toGCDMonoid O
  obtain ⟨v,e,he⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr (c1.mul_right c2)) fac
  exact ⟨e,v,he.symm.trans (mul_comm ..)⟩

private theorem septic_factor_positive {x y:ℤ} (nz:x≠0 ∨ y≠0) (f:Frame) (lo: -2<f.r) (hi:f.r<2) :
    0<f.ev (realFactor x y) := by
  have mass : 0<(x:ℝ)^2+(y:ℝ)^2 := by
    rcases nz with h|h
    · nlinarith only [sq_pos_of_ne_zero (show (x:ℝ)≠0 by exact_mod_cast h),sq_nonneg (y:ℝ)]
    · nlinarith only [sq_pos_of_ne_zero (show (y:ℝ)≠0 by exact_mod_cast h),sq_nonneg (x:ℝ)]
  have pos := mul_pos (mul_pos (show 0<2+f.r by linarith) (show 0<2-f.r by linarith)) mass
  rw [realFactor,map_add,map_add,map_pow,map_pow,map_mul,map_mul,map_intCast,map_intCast]
  have val : f.ev zetaTrace=f.r := by simp [Frame.ev,zetaTrace]
  rw [val]
  nlinarith only [pos,sq_nonneg (2*(x:ℝ)+f.r*y),sq_nonneg (2*(y:ℝ)+f.r*x)]

private theorem residues_square {x y a b:ℤ} (cp:IsCoprime x y)
    (h:x+y=a^2) (f:cyc x y=b^2) :
    (x%4=1 ∧ y%4=0) ∨ (y%4=1 ∧ x%4=0) := by
  have pp : ¬(4*(x:ZMod 8)=0 ∧ 4*(y:ZMod 8)=0) := by
    have even (u:ℤ) (h:4*(u:ZMod 8)=0) : (2:ℤ)∣u := by
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*u) 8).mp (by push_cast;exact h)
      exact ⟨k,by norm_num at hk;omega⟩
    exact fun p => (show ¬IsUnit (2:ℤ) by decide) (cp.isRelPrime (even x p.1) (even y p.2))
  have e1:=congrArg (fun n:ℤ => (n:ZMod 8)) h
  have e2:=congrArg (fun n:ℤ => (n:ZMod 8)) f
  dsimp [cyc] at e2
  push_cast at e1 e2
  have cert : ∀ x y a b:ZMod 8, ¬(4*x=0 ∧ 4*y=0) → x+y=a^2 →
      x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6=b^2 → (2*x=2 ∧ 2*y=0) ∨ (2*y=2 ∧ 2*x=0) := by decide +kernel
  have rem (u v:ℤ) (h:2*(u:ZMod 8)=2*(v:ZMod 8)) : u%4=v%4 := by
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*(u-v)) 8).mp (by push_cast;linear_combination h)
    norm_num at hk
    omega
  rcases cert x y a b pp e1 e2 with ⟨a,b⟩|⟨a,b⟩
  · left;exact ⟨rem x 1 (by simpa using a),rem y 0 (by simpa using b)⟩
  · right;exact ⟨rem y 1 (by simpa using a),rem x 0 (by simpa using b)⟩


theorem two_dvd_square {v:O} (h:(2:O)∣v^2) : (2:O)∣v := by
  obtain ⟨w,hw⟩ := h
  have gn := congrArg O.N hw
  rw [sq,O.norm_multiply,O.norm_multiply,show O.N (2:O)=8 by decide] at gn
  have dv := (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow (n:=2) (show (2:ℤ)∣(O.N v)^2 from ⟨4*O.N w,by linear_combination gn⟩)
  have ff := (ZMod.intCast_zmod_eq_zero_iff_dvd (O.N v) 2).mpr dv
  simp only [O.N,normForm,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at ff
  have loc : ∀ a b c:ZMod 2, normForm a b c=0 → a=0 ∧ b=0 ∧ c=0 := by decide
  obtain ⟨a,b,c⟩ := loc v.a v.b v.c ff
  obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v.a 2).mp a
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v.b 2).mp b
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v.c 2).mp c
  refine ⟨⟨i,j,k⟩,?_⟩
  ext <;> simp [mulCoord] <;> omega

/-- Reduce a primitive signed seventh sum to a coprime square norm factor
and a forced singular residue class of the linear factor at two. -/
theorem signed_sevenths_square_real

    {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^7+y^7=z^2) :
    ∃t:O, realFactor x y=t^2 ∧ (2:O)∣t-1 ∧ ((x%4=1∧y%4=0)∨(y%4=1∧x%4=0)) := by
  obtain ⟨a,b,h,f,co⟩ := seventh_split cp nz eq
  obtain ⟨e,v,ev⟩ := seventh_factor_unit co f
  have ne : x≠0 ∨ y≠0 := by by_contra! bad;rw [bad.1,bad.2] at eq;exact (pow_ne_zero 2 nz) (by simpa using eq.symm)
  have pos (f:Frame) (lo: -2<f.r) (hi:f.r<2) : 0<f.ev (e:O) := by
    have p := septic_factor_positive ne f lo hi
    rw [ev,map_mul,map_pow] at p
    exact pos_of_mul_pos_left p (sq_nonneg _)
  obtain ⟨r,s,t,u,vv,w⟩ := limits
  have er := pos F (by linarith) (by linarith)
  have es := pos F.cycle (show -2<F.s by linarith) (show F.s<2 by linarith)
  have et := pos F.cycle.cycle (show -2<F.t by linarith) (show F.t<2 by linarith)
  obtain ⟨c,hc⟩ := totally_positive_septic_unit_square e.isUnit er es et
  have power : realFactor x y=(c*v)^2 := by rw [ev,hc];ring
  have rem := residues_square cp h f
  have evenF (X Y:ℤ) (xm:X%4=1) (ym:Y%4=0) : (2:O)∣realFactor X Y-1 := by
    have xx : X=1+4*(X/4) := by omega
    have yy : Y=4*(Y/4) := by omega
    let a:O:=((X/4:ℤ):O)
    let b:O:=((Y/4:ℤ):O)
    have eX : (X:O)=1+4*a := by dsimp [a];exact_mod_cast xx
    have eY : (Y:O)=4*b := by dsimp [b];exact_mod_cast yy
    refine ⟨4*a+8*a^2+2*zetaTrace*b+8*zetaTrace*a*b+8*b^2,?_⟩
    rw [realFactor,eX,eY];ring
  have eF : (2:O)∣realFactor x y-1 := by
    rcases rem with ⟨xl,yl⟩|⟨yl,xl⟩
    · exact evenF x y xl yl
    · rw [show realFactor x y=realFactor y x by dsimp [realFactor];ring]; exact evenF y x yl xl
  refine ⟨c*v,power,?_,rem⟩
  apply two_dvd_square
  rw [power] at eF
  convert dvd_sub eF (dvd_mul_right (2:O) (c*v-1)) using 1 <;> ring

end BealLayers.SepticDescent.SquareTransfer

namespace BealLayers.SepticDescent.SquareTransfer

def ram : O := 4-zetaTrace^2

private theorem ram7 : O.N ram=7 := by decide

private theorem ram_dvd_seven : ram∣(7:O) := by
  have e:= O.norm_product ram
  rw [ram7] at e
  exact ⟨O.sigma ram*O.sigma (O.sigma ram),by rw [←mul_assoc];exact e.symm⟩

private theorem unit_of_norm {a:O} (h:IsUnit (O.N a)) : IsUnit a := by
  apply isUnit_of_dvd_unit (show a∣(O.N a:O) from ⟨O.sigma a*O.sigma (O.sigma a),by rw [←mul_assoc,O.norm_product]⟩)
  exact h.map (Int.castRingHom O)

private theorem ram_prime : Prime ram := by
  apply irreducible_iff_prime.mp
  apply irreducible_iff.mpr
  refine ⟨?_,?_⟩
  · rintro ⟨v,hv⟩
    have n : O.N ram*O.N (↑v⁻¹:O)=1 := by rw [←O.norm_multiply,←hv,Units.mul_inv];decide
    rw [ram7] at n;omega
  · intro a b h
    have e:=congrArg O.N h
    rw [ram7,O.norm_multiply] at e
    exact ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)).irreducible.isUnit_or_isUnit e).imp unit_of_norm unit_of_norm

theorem cd_coprime {C D t:O} {x y k:ℤ} (cp:IsCoprime x y) (seven:¬(7:ℤ)∣x+y)
    (c0:C≠0) (yk:y=4*k) (prod:C*D= -ram*(k:O)^2) (diff:C-D=t)
    (power:t^2=(x:O)^2+zetaTrace*x*y+(y:O)^2) : IsRelPrime C D := by
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors c0).mpr
  intro p pC pD pr
  have irr := pr.irreducible
  have pt : p∣t := diff ▸ dvd_sub pC pD
  have pA := (dvd_pow pt (by decide : (2:ℕ)≠0)).trans (dvd_of_eq power)
  have dvd : p∣ram*(k:O)^2 := by
    have m := prod ▸ dvd_mul_of_dvd_left pC D
    simpa only [neg_mul,dvd_neg] using m
  rcases pr.dvd_mul.mp dvd with rb|kk
  · have p7 := rb.trans ram_dvd_seven
    have pr3 : p∣zetaTrace-2 := rb.trans ⟨zetaTrace-zetaTrace^2,by decide⟩
    have pq : p∣(x+y:O)^2 := by
      convert dvd_sub pA (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pr3 (x:O)) (y:O)) using 1
      ring
    have lin := pr.dvd_of_dvd_pow pq
    have ci : IsCoprime (7:ℤ) (x+y) := Int.isCoprime_iff_nat_coprime.mpr
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (fun h => seven (Int.natAbs_dvd_natAbs.mp h)))
    have cg := ci.map (Int.castRingHom O)
    exact irr.not_isUnit (cg.isRelPrime (by simpa using p7) (by simpa using lin))
  · have pk := pr.dvd_of_dvd_pow kk
    have py : p∣(y:O) := by rw [yk,Int.cast_mul]; exact dvd_mul_of_dvd_right pk _
    have px : p∣(x:O)^2 := by
      convert dvd_sub (dvd_sub pA (dvd_pow py (by decide : (2:ℕ)≠0))) (dvd_mul_of_dvd_right py (zetaTrace*x)) using 1
      ring
    exact irr.not_isUnit ((cp.map (Int.castRingHom O)).isRelPrime (pr.dvd_of_dvd_pow px) py)

private theorem unramified_factor_vectors {F H:O} {x y k:ℤ} (yk:y=4*k) (kn:k≠0)
    (cop:IsRelPrime F H) (prod:F*H=(k:O)^2)
    (sum:F-ram*H=(x:O)+2*zetaTrace*k) :
    ∃ (e:Oˣ) (U V:O), (x:O)=(e:O)*(U^2-V^2) ∧
      (y:O)=(e:O)*(2*U*V+zetaTrace*V^2) := by
  let := UniqueFactorizationMonoid.toGCDMonoid O
  obtain ⟨u,e,eu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cop) prod
  have uk : u^2∣(k:O)^2 := by
    refine ⟨(e:O)*H,?_⟩
    rw [←prod,←eu]; ring
  obtain ⟨l,ul⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp uk
  let j : O := (↑e⁻¹:O)*l
  have kj : (k:O)=(e:O)*u*j := by
    rw [ul]; dsimp [j]
    calc u*l = ((e:O)*(↑e⁻¹:O))*(u*l) := by simp
         _ = _ := by ring
  have f0 : F≠0 := by
    intro z; have nk : (k:O)≠0 := by exact_mod_cast kn
    exact (pow_ne_zero 2 nk) (by simpa [z] using prod.symm)
  have hh : H=(e:O)*j^2 := by
    apply mul_left_cancel₀ f0
    rw [prod,kj,←eu];ring
  have rel : zetaTrace^2-4= -ram := by dsimp [ram];ring
  refine ⟨e,u-zetaTrace*j,2*j,?_,?_⟩
  · rw [←eu,hh,kj] at sum
    linear_combination -sum-(e:O)*j^2*rel
  · rw [yk,Int.cast_mul,kj];ring

/-- A primitive square-output solution with the normalized local square
class yields an integral cyclotomic square up to a real cyclotomic unit. -/
theorem septic_square_associated_vectors {x y:ℤ} {t:O} (cp:IsCoprime x y)
    (seven:¬(7:ℤ)∣x+y) (yn:y≠0) (xm:x%4=1) (ym:y%4=0)
    (mark:realFactor x y=t^2) (tmod:(2:O)∣t-1) :
    ∃ (e:Oˣ) (U V:O), (x:O)=(e:O)*(U^2-V^2) ∧
      (y:O)=(e:O)*(2*U*V+zetaTrace*V^2) := by
  obtain ⟨k,yk⟩ : ∃k:ℤ,y=4*k := ⟨y/4,by omega⟩
  obtain ⟨l,xl⟩ : ∃l:ℤ,x=1+4*l := ⟨x/4,by omega⟩
  obtain ⟨h,th⟩ := tmod
  have kn : k≠0 := fun z => yn (by rw [yk,z,mul_zero])
  let m : O := (x:O)+2*zetaTrace*k
  let C : O := 1+2*(l:O)+zetaTrace*k+h
  let D := C-t
  have plus : C+D=m := by dsimp [D,C,m];rw [xl];push_cast;linear_combination -th
  have diff : C-D=t := by dsimp [D];ring
  have power : t^2=(x:O)^2+zetaTrace*x*y+(y:O)^2 := mark.symm
  have prod : C*D= -ram*(k:O)^2 := by
    have ds : 4*(C*D)=(C+D)^2-(C-D)^2 := by ring
    rw [plus,diff,power] at ds
    dsimp [m] at ds
    rw [yk] at ds
    push_cast at ds
    apply mul_left_cancel₀ (show (4:O)≠0 by norm_num)
    dsimp [ram];linear_combination ds
  have rn := ram_prime.ne_zero
  have nz : C*D≠0 := by
    rw [prod];exact mul_ne_zero (neg_ne_zero.mpr rn) (pow_ne_zero _ (by exact_mod_cast kn))
  have co := cd_coprime cp seven (left_ne_zero_of_mul nz) yk prod diff power
  have markRam : ram∣C*D := ⟨-(k:O)^2,by rw [prod];ring⟩
  rcases ram_prime.dvd_mul.mp markRam with cm|dm
  · obtain ⟨E,cE⟩ := cm
    have p : D*(-E)=(k:O)^2 := by apply mul_left_cancel₀ rn;rw [cE] at prod;linear_combination -prod
    have co' : IsRelPrime D (-E) := (co.symm.of_dvd_right (cE ▸ dvd_mul_left E ram)).neg_right
    apply unramified_factor_vectors yk kn co' p
    linear_combination plus-cE
  · obtain ⟨E,dE⟩ := dm
    have p : C*(-E)=(k:O)^2 := by apply mul_left_cancel₀ rn;rw [dE] at prod;linear_combination -prod
    have co' : IsRelPrime C (-E) := (co.of_dvd_right (dE ▸ dvd_mul_left E ram)).neg_right
    apply unramified_factor_vectors yk kn co' p
    linear_combination plus-dE

end BealLayers.SepticDescent.SquareTransfer

namespace BealLayers.SepticDescent.SquareTransfer
open UnitReduction

private theorem chi_unit : IsUnit zetaTrace := isUnit_iff_exists_inv.mpr
  ⟨O.sigma zetaTrace*O.sigma (O.sigma zetaTrace),by decide⟩

private def residue (u:O) (a b c:ZMod 4) : Prop :=
  let p := mulCoord a b c a b c
  let q := mulCoord b c a b c a
  let r := mulCoord c a b c a b
  mulCoord (u.a:ZMod 4) u.b u.c p q r= -1 ∧
  mulCoord (u.b:ZMod 4) u.c u.a q r p= -1 ∧
  mulCoord (u.c:ZMod 4) u.a u.b r p q= -1

private instance (u:O) (a b c:ZMod 4) : Decidable (residue u a b c) := by unfold residue;infer_instance

private theorem square_image (u w:O) (h:(4:O)∣u*w^2-1) : residue u w.a w.b w.c := by
  obtain ⟨d,hd⟩ := h
  have a:=congrArg O.a hd
  have b:=congrArg O.b hd
  have c:=congrArg O.c hd
  simp only [sq,O.a_mul,O.b_mul,O.c_mul,O.a_sub,O.b_sub,O.c_sub,O.a_ofNat,O.b_ofNat,O.c_ofNat,
    O.a_one,O.b_one,O.c_one] at a b c
  have cast (i j:ℤ) (h:i+1=4*j) : (i:ZMod 4)= -1 := by
    have e:=congrArg (fun z:ℤ=>(z:ZMod 4)) h
    push_cast at e
    rw [show (4:ZMod 4)=0 by decide,zero_mul] at e
    linear_combination e
  have scale (p q r:ℤ) : mulCoord (-4) (-4) (-4) p q r=4*p := by dsimp [mulCoord];ring
  simp only [scale,sub_neg_eq_add] at a b c
  have A:=cast _ _ a
  have B:=cast _ _ b
  have C:=cast _ _ c
  dsimp [residue,mulCoord]
  dsimp [mulCoord] at A B C
  push_cast at A B C
  exact ⟨A,B,C⟩

set_option maxHeartbeats 2000000 in
private theorem lift_mod4 (e:Oˣ) {U:O} (res:(4:O)∣(e:O)*U^2-1) : ∃r:O,(e:O)=r^2 := by
  obtain ⟨a,b,c,h⟩ := unit_generated e.isUnit
  let v:=u0^(a/2)*u1^(b/2)*u2^(c/2)
  let d:=u0^(a%2)*u1^(b%2)*u2^(c%2)
  have split (u:O)(n:ℕ) : u^n=u^(n%2)*(u^(n/2))^2 := by
    conv_lhs => rw [←Nat.mod_add_div n 2]
    rw [pow_add,Nat.mul_comm 2,pow_mul]
  have eq : (e:O)=d*v^2 := by rw [h,split u0 a,split u1 b,split u2 c];dsimp only [d,v];ring
  have dz : (4:O)∣d*(v*U)^2-1 := by convert res using 1;rw [eq];ring
  have code:=square_image d (v*U) dz
  have par (i:ℕ) : i%2=0 ∨ i%2=1 := by omega
  rcases par a with i|i <;> rcases par b with j|j <;> rcases par c with k|k
  · exact ⟨v,by simpa only [d,i,j,k,pow_zero,mul_one,one_mul] using eq⟩
  all_goals exfalso
  all_goals simp only [d,i,j,k,pow_zero,pow_one,mul_one,one_mul] at code
  · exact (by decide +kernel : ∀a b c:ZMod 4, ¬residue u2 a b c) _ _ _ code
  · exact (by decide +kernel : ∀a b c:ZMod 4, ¬residue u1 a b c) _ _ _ code
  · exact (by decide +kernel : ∀a b c:ZMod 4, ¬residue (u1*u2) a b c) _ _ _ code
  · exact (by decide +kernel : ∀a b c:ZMod 4, ¬residue u0 a b c) _ _ _ code
  · exact (by decide +kernel : ∀a b c:ZMod 4, ¬residue (u0*u2) a b c) _ _ _ code
  · exact (by decide +kernel : ∀a b c:ZMod 4, ¬residue (u0*u1) a b c) _ _ _ code
  · exact (by decide +kernel : ∀a b c:ZMod 4, ¬residue (u0*u1*u2) a b c) _ _ _ code

theorem unit_residue_square {e:Oˣ} {U V:O} {x y:ℤ} (xm:x%4=1) (ym:y%4=0)
    (re:(x:O)=(e:O)*(U^2-V^2)) (im:(y:O)=(e:O)*(2*U*V+zetaTrace*V^2)) :
    ∃r:O,(e:O)=r^2 := by
  have xx : x=1+4*(x/4) := by omega
  have yy : y=4*(y/4) := by omega
  have iy : (2:O)∣(y:O) := ⟨2*((y/4:ℤ):O),by exact_mod_cast (show y=2*(2*(y/4)) by omega)⟩
  have iv : (2:O)∣((e:O)*zetaTrace)*V^2 := by
    rw [im] at iy
    convert dvd_sub iy (dvd_mul_right (2:O) ((e:O)*U*V)) using 1 <;> ring
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp (e.isUnit.mul chi_unit)
  have vv : (2:O)∣V^2 := by
    convert dvd_mul_of_dvd_left iv s using 1
    calc V^2=1*V^2 := (one_mul _).symm
         _=((e:O)*zetaTrace*s)*V^2 := by rw [hs]
         _=_ := by ring
  obtain ⟨w,hw⟩ := two_dvd_square vv
  apply lift_mod4 (U:=U) e
  refine ⟨((x/4:ℤ):O)+(e:O)*w^2,?_⟩
  rw [hw] at re
  have eX : (x:O)=1+4*((x/4:ℤ):O) := by exact_mod_cast xx
  linear_combination eX-re

end BealLayers.SepticDescent.SquareTransfer

namespace BealLayers.SepticDescent.SquareTransfer

/-- The quadratic presentation of the seventh cyclotomic integers over
their maximal real subring. -/
abbrev I := QuadraticAlgebra O (-1) zetaTrace

def zeta : I := ⟨0,1⟩

private theorem swap_square {x y:ℤ} (p:∃s:I,s^2=(y:I)+zeta*(x:I)) :
    ∃s:I,s^2=(x:I)+zeta*(y:I) := by
  obtain ⟨s,hs⟩ := p
  have zz : zeta*star zeta=1 := by decide +kernel
  have z8 : zeta^8=zeta := by decide +kernel
  refine ⟨zeta^4*star s,?_⟩
  rw [mul_pow,←pow_mul,show 4*2=8 by decide,z8,←star_pow,hs,star_add,star_mul',star_intCast,star_intCast]
  linear_combination (x:I)*zz

private theorem vectors_to_square {x y:ℤ} {U V:O} (re:(x:O)=U^2-V^2)
    (im:(y:O)=2*U*V+zetaTrace*V^2) : ∃s:I,s^2=(x:I)+zeta*(y:I) := by
  refine ⟨⟨U,V⟩,?_⟩
  apply QuadraticAlgebra.ext
  · simp [zeta,pow_two,QuadraticAlgebra.re_mul]
    linear_combination -re
  · simp [zeta,pow_two,QuadraticAlgebra.im_mul]
    linear_combination -im

private theorem oriented_square {x y:ℤ} {t:O} (cp:IsCoprime x y) (un:¬(7:ℤ)∣x+y)
    (yn:y≠0) (xm:x%4=1) (ym:y%4=0) (mark:realFactor x y=t^2) (tm:(2:O)∣t-1) :
    ∃s:I,s^2=(x:I)+zeta*(y:I) := by
  obtain ⟨e,U,V,re,im⟩ := septic_square_associated_vectors cp un yn xm ym mark tm
  obtain ⟨r,er⟩ := unit_residue_square xm ym re im
  apply vectors_to_square (U:=r*U) (V:=r*V)
  · rw [re,er];ring
  · rw [im,er];ring

/-- The linear cyclotomic factor is an actual integral square at every
primitive, nonzero, signed seventh-power sum with square output. -/
theorem signed_seventh_pair_cyclotomic_square {x y z:ℤ} (cp:IsCoprime x y)
    (xn:x≠0) (yn:y≠0) (zn:z≠0) (eq:x^7+y^7=z^2) :
    ∃s:I,s^2=(x:I)+zeta*(y:I) := by
  obtain ⟨t,mark,tm,res⟩ := signed_sevenths_square_real cp zn eq
  have un : ¬(7:ℤ)∣x+y := fun h => PhiSeven.ramified_seventh_sum cp h zn eq
  rcases res with ⟨xm,ym⟩|⟨ym,xm⟩
  · exact oriented_square cp un yn xm ym mark tm
  · apply swap_square
    apply oriented_square (t:=t) cp.symm (by simpa [add_comm] using un) xn ym xm _ tm
    rw [←mark];dsimp [realFactor];ring

end BealLayers.SepticDescent.SquareTransfer
