import Mathlib

namespace BealLayers

open WeierstrassCurve
open IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing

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

end BealLayers


namespace BealLayers.CubicOddFrey
open WeierstrassCurve
open IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing

/-- Extract the maximal fourth power from a positive base. -/
theorem fourth_power_extraction (b:ℕ) (bp:0<b) :
    ∃ h s:ℕ, 0<h ∧ 0<s ∧ b=h^4*s ∧ ∀q:ℕ, q.Prime → ¬q^4∣s := by
  let P (h:ℕ) := h^4∣b
  let h := Nat.findGreatest P b
  have hd : h^4∣b := Nat.findGreatest_spec (show 1≤b by omega) (show P 1 by simp [P])
  obtain ⟨s,bs⟩ := hd
  have hp : 0<h := by
    by_contra! hn
    have z : h=0 := by omega
    simp [z] at bs
    omega
  have sp : 0<s := by
    by_contra! sn
    have z : s=0 := by omega
    simp [z] at bs
    omega
  refine ⟨h,s,hp,sp,bs,?_⟩
  intro q qp sq
  have dq : (h*q)^4∣b := by rw [bs,mul_pow];exact Nat.mul_dvd_mul_left _ sq
  have gt : h<h*q := by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left qp.one_lt hp
  exact Nat.findGreatest_is_greatest (P:=P) gt
    (Nat.le_of_dvd bp ((dvd_pow_self _ (by decide : 4≠0)).trans dq)) dq

/-- For b=h⁴s the short Weierstrass model absorbs the fourth-power part
of b. The quadratic coefficient vanishes. -/
def model {R:Type*} [CommRing R] (a b h s:R) (m:ℕ) : WeierstrassCurve R :=
  ⟨0,0,0,3*a*s,2*h^2*s^2*b^m⟩

theorem model_invariants {R:Type*} [CommRing R] {a b c h s:R} {m n:ℕ}
    (rep:b=h^4*s) (eq:a^3+b^(2*m+1)=c^n) :
    (model a b h s m).c₄= -144*a*s ∧ (model a b h s m).c₆= -1728*h^2*s^2*b^m ∧
      (model a b h s m).Δ= -1728*s^3*c^n := by
  constructor
  · simp [model,c₄,b₂,b₄]; ring
  constructor
  · simp [model,c₆,b₂,b₄,b₆]; ring
  · have split : b^(2*m+1)=(b^m)^2*(h^4*s) := by
      rw [←rep,pow_succ b (2*m),show 2*m=m*2 by omega,pow_mul]
    rw [←eq,split]
    simp [model,Δ,b₂,b₄,b₆,b₈];ring

private theorem unit_valuation {p n:ℕ} [Fact p.Prime] :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n:ℚ_[p])=1 ↔ ¬p∣n := by
  rw [←map_natCast (algebraMap ℤ_[p] ℚ_[p]),valuation_eq_one_iff_notMem]
  change ¬ (n:ℤ_[p])∈IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  rw [←PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast,ZMod.natCast_eq_zero_iff]

private theorem bad_valuation {p n:ℕ} [Fact p.Prime] :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n:ℚ_[p])<1 ↔ p∣n := by
  rw [←map_natCast (algebraMap ℤ_[p] ℚ_[p]),valuation_lt_one_iff_mem]
  change (n:ℤ_[p])∈IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  rw [←PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast,ZMod.natCast_eq_zero_iff]

private theorem no_constants {p:ℕ} (pp:p.Prime) (p5:5≤p) :
    ¬p∣1728 ∧ ¬p∣144 := by
  have n : ¬p∣12 := by
    intro h
    have split := pp.dvd_mul.mp (show p∣3*2^2 by simpa using h)
    have three := Nat.prime_dvd_prime_iff_eq pp Nat.prime_three
    have two := Nat.prime_dvd_prime_iff_eq pp Nat.prime_two
    rcases split with t|t
    · have := three.mp t; omega
    · have := two.mp (pp.dvd_of_dvd_pow t); omega
  exact ⟨fun d => n (pp.dvd_of_dvd_pow (show p∣12^3 by simpa using d)),
    fun d => n (pp.dvd_of_dvd_pow (show p∣12^2 by simpa using d))⟩

/-- At p≥5 the model has good reduction away from s*c, and multiplicative
reduction at each prime of the right-hand base c in a primitive equation. -/
theorem reduction {a b c h s m n p:ℕ} [hp:Fact p.Prime] (p5:5≤p) (np:0<n)
    (cop:a.Coprime b) (rep:b=h^4*s) (eq:a^3+b^(2*m+1)=c^n) :
    let E := model (a:ℚ_[p]) b h s m
    (¬p∣s*c → E.HasGoodReduction ℤ_[p]) ∧ (p∣c → E.HasMultiplicativeReduction ℤ_[p]) := by
  dsimp only
  let E := model (a:ℚ_[p]) b h s m
  let : E.IsIntegral ℤ_[p] := ⟨⟨model (a:ℤ_[p]) b h s m,by ext <;> simp [E,model,baseChange] <;> first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inl (Or.inl rfl))⟩⟩
  have pp := hp.out
  have k := no_constants pp p5
  have inv := model_invariants (R:=ℚ_[p]) (a:=(a:ℚ_[p])) (c:=(c:ℚ_[p]))
    (by exact_mod_cast rep : (b:ℚ_[p])=(h:ℚ_[p])^4*s) (by exact_mod_cast eq)
  have delta : E.Δ= -((1728*s^3*c^n:ℕ):ℚ_[p]) := by push_cast;linear_combination inv.2.2
  have c4 : E.c₄= -((144*a*s:ℕ):ℚ_[p]) := by push_cast;linear_combination inv.1
  constructor
  · intro off
    have dn : ¬p∣1728*s^3*c^n := by
      intro d
      rcases pp.dvd_mul.mp d with h|h
      · rcases pp.dvd_mul.mp h with t|t
        · exact k.1 t
        · exact off (dvd_mul_of_dvd_left (pp.dvd_of_dvd_pow t) _)
      · exact off (dvd_mul_of_dvd_right (pp.dvd_of_dvd_pow h) _)
    have unit : valuation ℚ_[p] (maximalIdeal ℤ_[p]) E.Δ=1 := by rw [delta,Valuation.map_neg,unit_valuation];exact dn
    have minimal : E.IsMinimal ℤ_[p] := by
      constructor; constructor
      · simpa only [one_smul] using (inferInstance : E.IsIntegral ℤ_[p])
      · intro C hC val; simp only [one_smul]; apply Subtype.coe_le_coe.mp
        rw [valuation_Δ_aux_eq_of_isIntegral ℤ_[p] E,unit]
        exact (valuation_Δ_aux ℤ_[p] (C • E)).property
    exact {toIsMinimal:=minimal,goodReduction:=unit}
  · intro pc
    have hit := dvd_pow pc np.ne'
    have psum : p∣a^3+b^(2*m+1) := eq ▸ hit
    have mismatch : ¬p∣a ∧ ¬p∣b := by
      have ex := fun pa pb => (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pa pb) cop
      constructor
      · intro pa;exact ex pa (pp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow pa (by decide : 3≠0))).mp psum))
      · intro pb;exact ex (pp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow pb (by omega : 2*m+1≠0))).mp psum)) pb
    have noS : ¬p∣s := fun d => mismatch.2 (rep ▸ dvd_mul_of_dvd_right d _)
    have noC : ¬p∣144*a*s := by
      intro d
      exact (pp.dvd_mul.mp ((pp.dvd_mul.mp d).resolve_right noS)).elim k.2 mismatch.1
    have unit : valuation ℚ_[p] (maximalIdeal ℤ_[p]) E.c₄=1 := by rw [c4,Valuation.map_neg,unit_valuation];exact noC
    have bad : valuation ℚ_[p] (maximalIdeal ℤ_[p]) E.Δ<1 := by rw [delta,Valuation.map_neg,bad_valuation];exact dvd_mul_of_dvd_right hit _
    exact {toIsMinimal:=BealLayers.minimal_of_c₄_unit ℤ_[p] E unit,badReduction:=bad,multiplicativeReduction:=unit}

end BealLayers.CubicOddFrey
namespace BealLayers.CubicOddFrey

theorem j_relation {R : Type*} [CommRing R] {a b c h s:R} {m n:ℕ}
    (rep:b=h^4*s) (eq:a^3+b^(2*m+1)=c^n) :
    c^n * (model a b h s m).c₄^3 = 1728*a^3 * (model a b h s m).Δ := by
  obtain ⟨h4,_,hd⟩ := model_invariants rep eq
  rw [h4,hd];ring

theorem discriminant_valuation {a b c h s m n p:ℕ} [hp:Fact p.Prime] (p5:5≤p)
    (sp:0<s) (cp:0<c) (rep:b=h^4*s) (eq:a^3+b^(2*m+1)=c^n) :
    padicValInt p (model (a:ℤ) b h s m).Δ = 3*padicValNat p s+n*padicValNat p c := by
  have inv := model_invariants (R:=ℤ) (a:=(a:ℤ)) (c:=(c:ℤ))
    (by exact_mod_cast rep : (b:ℤ)=(h:ℤ)^4*s) (by exact_mod_cast eq)
  have delta : (model (a:ℤ) b h s m).Δ= -((1728*s^3*c^n:ℕ):ℤ) := by
    push_cast;linear_combination inv.2.2
  have no12 : ¬p∣1728 := by
    intro d
    have hd := hp.out.dvd_of_dvd_pow (show p∣12^3 by simpa using d)
    have split := hp.out.dvd_mul.mp (show p∣3*2^2 by simpa using hd)
    rcases split with h3|h2
    · have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h3;omega
    · have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h2);omega
  rw [delta,padicValInt,Int.natAbs_neg,Int.natAbs_natCast,
    padicValNat.mul (by positivity) (pow_pos cp _).ne',padicValNat.mul (by decide) (pow_pos sp _).ne',
    padicValNat.eq_zero_of_not_dvd no12,zero_add,padicValNat.pow,padicValNat.pow]

theorem discriminant_marks {a b c h s m n p:ℕ} [hp:Fact p.Prime] (p5:5≤p)
    (sp:0<s) (cp:0<c) (np:0<n) (cop:a.Coprime b) (rep:b=h^4*s)
    (sf:¬p^4∣s) (eq:a^3+b^(2*m+1)=c^n) :
    let v := padicValInt p (model (a:ℤ) b h s m).Δ
    (p∣c → v = n*padicValNat p c) ∧
      (p∣s → v=3 ∨ v=6 ∨ v=9) := by
  dsimp only
  rw [discriminant_valuation p5 sp cp rep eq]
  have sep (pc:p∣c) (ps:p∣s) : False := by
    have pb : p∣b := rep ▸ dvd_mul_of_dvd_right ps _
    have pm : p∣a^3+b^(2*m+1) := eq ▸ dvd_pow pc np.ne'
    have pa := hp.out.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow pb (by omega : 2*m+1≠0))).mp pm)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.out.one_lt pa pb) cop
  constructor
  · intro pc;rw [padicValNat.eq_zero_of_not_dvd (sep pc)];simp
  · intro ps
    rw [padicValNat.eq_zero_of_not_dvd (fun pc => sep pc ps),mul_zero,add_zero]
    have upper : ¬4≤padicValNat p s := fun e => sf ((padicValNat_dvd_iff_le sp.ne').mpr e)
    have lower : 1≤padicValNat p s := (padicValNat_dvd_iff_le sp.ne').mp (by simpa using ps)
    omega
end BealLayers.CubicOddFrey
