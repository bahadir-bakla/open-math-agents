import Mathlib

namespace BealLayers.CubicOddSquarefreeFrey

/-- At a prime congruent to 2 modulo 3 both cubic-base reductions have trace
zero: their affine equations have one x-coordinate for each y. -/
theorem cubic_trace_zero_affine {p:ℕ} [hp:Fact p.Prime] (rem:p%3=2) (k:ZMod p) :
    Nat.card {xy:ZMod p × ZMod p // xy.2^2=xy.1^3+k} = p := by
  let d := (2*p-1)/3
  have ex : 3*d=(p-1)*2+1 := by dsimp [d];omega
  have cube (x:ZMod p) : (x^3)^d=x := by
    by_cases z:x=0
    · subst x
      have pos : d≠0 := by omega
      simp [pos]
    rw [←pow_mul,ex,pow_succ,pow_mul,ZMod.pow_card_sub_one_eq_one z,one_pow,one_mul]
  have cube' (x:ZMod p) : (x^d)^3=x := by rw [←pow_mul,mul_comm,pow_mul,cube]
  let f : {xy:ZMod p × ZMod p // xy.2^2=xy.1^3+k} ≃ ZMod p :=
    {toFun := fun z => z.val.2
     invFun := fun y => ⟨⟨(y^2-k)^d,y⟩,by simp [cube']⟩
     left_inv := by
       rintro ⟨⟨x,y⟩,e⟩
       apply Subtype.ext
       change ((y^2-k)^d,y)=(x,y)
       change y^2=x^3+k at e
       simp [e,cube]
     right_inv := fun _ => rfl}
  rw [Nat.card_congr f,Nat.card_eq_fintype_card,ZMod.card]

end BealLayers.CubicOddSquarefreeFrey
