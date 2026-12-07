import Mathlib

/-! Finite congruences and the exact root floor on a fixed ray of the (3,5,11) conics. -/

namespace BealLayers

/-- A lift in the prescribed interval of one complete residue period. -/
theorem near_crt_lift {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (a b H : ℕ) : ∃ x : ℕ, H < x ∧ x ≤ H+m*n ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  obtain ⟨z,hmz,hnz⟩ := Nat.chineseRemainder hc a b
  let P := m*n
  have hp : 0 < P := Nat.mul_pos hm hn
  let : NeZero P := ⟨hp.ne'⟩
  let t : ZMod P := (z : ZMod P) - (H+1 : ℕ)
  let x : ℕ := H+1+t.val
  have ht := ZMod.val_lt t
  have congr : x ≡ z [MOD P] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    dsimp only [x]
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
    dsimp only [t]
    abel
  exact ⟨x,by dsimp [x]; omega, by change H+1+t.val ≤ H+P; omega,
    (congr.of_dvd (dvd_mul_right m n)).trans hmz,(congr.of_dvd (dvd_mul_left n m)).trans hnz⟩

/-- One exact prime multiplicity and at least two different prime factors
can be imposed while lifting a pair of compatible coprime-modulus classes. -/
theorem rich_crt_lift {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (a b H : ℕ) : ∃ x : ℕ, H < x ∧ x ≡ a [MOD m] ∧ x ≡ b [MOD n] ∧
      (¬ IsPrimePow x) ∧ (∀ u e : ℕ, 2 ≤ e → x ≠ u^e) := by
  let M := m*n
  have hM : 0 < M := Nat.mul_pos hm hn
  obtain ⟨z,hmz,hnz⟩ := Nat.chineseRemainder hc a b
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (n := M+1) (by omega)
  have hqM : ¬ q ∣ M := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hqd)
  have co := ((hq.coprime_iff_not_dvd.mpr hqM).symm).pow_right 2
  obtain ⟨x,large,_,hxM,hxq⟩ := near_crt_lift hM (pow_pos hq.pos 2) co z q (max H q)
  have qx := (hxq.dvd_iff (dvd_pow_self q two_ne_zero)).mpr (dvd_refl q)
  have qsq : ¬ q^2 ∣ x := by
    intro h
    have bad := (hxq.dvd_iff (dvd_refl _)).mp h
    have bigger := Nat.pow_lt_pow_right hq.one_lt (by decide : 1<2)
    rw [pow_one] at bigger
    exact bigger.not_ge (Nat.le_of_dvd hq.pos bad)
  have nopow (u e : ℕ) (he : 2 ≤ e) (hh : x = u^e) : False := by
    have qu := hq.dvd_of_dvd_pow (hh ▸ qx)
    exact qsq (hh ▸ (pow_dvd_pow_of_dvd qu 2).trans (pow_dvd_pow u he))
  have notpp : ¬ IsPrimePow x := by
    rintro ⟨u,e,hu,he,hh⟩
    by_cases hge : 2 ≤ e
    · exact nopow u e hge hh.symm
    have he1 : e=1 := by omega
    rw [he1,pow_one] at hh
    subst u
    have primeX := Nat.prime_iff.mpr hu
    have := (Nat.prime_dvd_prime_iff_eq hq primeX).mp qx
    omega
  exact ⟨x,by omega,(hxM.of_dvd (dvd_mul_right m n)).trans hmz,
    (hxM.of_dvd (dvd_mul_left n m)).trans hnz,notpp,nopow⟩

end BealLayers

namespace BealLayers

/-- The degree window for a fixed rational ray. D fills a bounded CRT period
just above the cube root of C^4. The admissible period grows without bound. -/
theorem fixed_ray_power_window {c b d s : ℕ} (hc : 2≤c) (hs : 0<s)
    (hscale : (64*s)^3 ≤ c) (hb : 65536*b ≤ c)
    (hlo : Nat.nthRoot 3 (c^4)+1 < d) (hhi : d ≤ Nat.nthRoot 3 (c^4)+s) :
    let a := c*d^2-65536*b
    a+65536*b=c*d^2 ∧ c<a ∧ c^11<a^3+b^5 ∧ a^3+b^5<(c+1)^11 := by
  let L := Nat.nthRoot 3 (c^4)
  let a := c*d^2-65536*b
  change L+1<d at hlo
  change d≤L+s at hhi
  have cpos : 0<c := by omega
  have mono {i j : ℕ} (h : i≤j) := Nat.pow_le_pow_right cpos h
  have Lb : 64*s*c ≤ L := by
    apply (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr
    rw [mul_pow,show c^4=c*c^3 by ring]
    exact Nat.mul_le_mul_right _ hscale
  have LL : L^3 ≤ c^4 := (Nat.le_nthRoot_iff (by decide : 3≠0)).mp (le_refl L)
  have LU : c^4 < (L+1)^3 := (Nat.nthRoot_lt_iff (by decide : 3≠0)).mp (Nat.lt_succ_self L)
  have sl : s≤L := by
    have h := Nat.le_mul_of_pos_right (64*s) cpos
    omega
  have lowbase : c*(L+1)^2 < a := by
    have lb := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show L+2≤d by omega) 2)
    have step : c*(L+1)^2+2*c ≤ c*(L+2)^2 := by ring_nf; omega
    dsimp [a]
    omega
  have haeq : a+65536*b=c*d^2 := Nat.sub_add_cancel (by
    have : 0<d^2 := pow_pos (by omega) _
    exact hb.trans (Nat.le_mul_of_pos_right _ this))
  have ca : c<a := by
    have := Nat.le_mul_of_pos_right c (show 0<(L+1)^2 by positivity)
    omega
  have hplus : (L+s)^6 ≤ L^6 + 63*s*L^5 := by
    obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le sl
    rw [hg]
    ring_nf
    omega
  have clb : 63*s*c ≤ L := by
    exact (Nat.mul_le_mul_right c (by omega : 63*s≤64*s)).trans Lb
  have highaux : c*d^6 ≤ (c+1)*L^6 := calc
    c*d^6 ≤ c*(L^6+63*s*L^5) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hhi 6).trans hplus)
    _ = c*L^6+(63*s*c)*L^5 := by ring
    _ ≤ c*L^6+L*L^5 := Nat.add_le_add_left (Nat.mul_le_mul_right _ clb) _
    _ = (c+1)*L^6 := by ring
  have highroot : L^6 ≤ c^8 := by simpa only [← pow_mul] using Nat.pow_le_pow_left LL 2
  have high : a^3 ≤ c^11+c^10 := calc
    a^3 ≤ (c*d^2)^3 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    _ = c^2*(c*d^6) := by ring
    _ ≤ c^2*((c+1)*L^6) := Nat.mul_le_mul_left _ highaux
    _ ≤ c^2*((c+1)*c^8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ highroot)
    _ = c^11+c^10 := by ring
  have hnxt : c^11+11*c^10 ≤ (c+1)^11 := by ring_nf; omega
  have blow := (Nat.pow_le_pow_left (show b≤c by omega) 5).trans (mono (by decide : 5≤10))
  have strict : c^11<a^3 := calc
    c^11 = c^3*(c^4)^2 := by ring
    _ < c^3*((L+1)^3)^2 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left LU (by decide : 2≠0)) (pow_pos cpos _)
    _ = (c*(L+1)^2)^3 := by ring
    _ < a^3 := Nat.pow_lt_pow_left lowbase (by decide)
  change a+65536*b=c*d^2 ∧ c<a ∧ c^11<a^3+b^5 ∧ a^3+b^5<(c+1)^11
  exact ⟨haeq,ca,by omega,by have := pow_pos cpos 10; omega⟩

/-- One fixed ray on the coefficient conics passes all three local square
tests, including every prime of the bases that was not fixed by CRT. -/
theorem fixed_ray_conic_tests {a b c d : ℕ} (hd : 0<d) (haOdd : Odd a)
    (ha : a+65536*b=c*d^2) :
    (a:ℚ)*(1/(d:ℚ))^2+(b:ℚ)*(256/(d:ℚ))^2=c ∧
    ∀ q : ℕ, q.Prime → (q∣a → IsSquare ((b:ZMod q)*c)) ∧
      (q∣b → IsSquare ((a:ZMod q)*c)) ∧ (q∣c → IsSquare (-((a:ZMod q)*b))) := by
  constructor
  · have h : (a:ℚ)+65536*(b:ℚ)=(c:ℚ)*(d:ℚ)^2 := by exact_mod_cast ha
    field_simp
    linear_combination h
  intro q hq
  let : Fact q.Prime := ⟨hq⟩
  have eqZ := congrArg (fun n : ℕ => (n : ZMod q)) ha
  push_cast at eqZ
  refine ⟨?_,?_,?_⟩
  · intro hqa
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hqa
    have nq : ¬ q∣2 := fun h => haOdd.not_two_dvd_nat
      (((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h) ▸ hqa)
    have h256 : (256:ZMod q) ≠ 0 := by
      change ((256:ℕ):ZMod q) ≠ 0
      exact fun h => nq (hq.dvd_of_dvd_pow (show q ∣ 2^8 from (ZMod.natCast_eq_zero_iff _ _).mp h))
    use (c:ZMod q)*d/256
    field_simp
    rw [hz,zero_add] at eqZ
    linear_combination (c:ZMod q)*eqZ
  · intro hqb
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hqb
    simp [hz] at eqZ
    use (c:ZMod q)*d
    rw [eqZ]
    ring
  · intro hqc
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hqc
    rw [hz,zero_mul] at eqZ
    use 256*(b:ZMod q)
    linear_combination -(b:ZMod q)*eqZ

end BealLayers

namespace BealLayers

/-- A composite with at least two prime divisors and no representation as
a power of exponent two or greater. -/
def primitiveComposite (n : ℕ) : Prop :=
  ¬ IsPrimePow n ∧ (∀ x e : ℕ, 2≤e → n ≠ x^e)

/-- A fixed conic ray supports arbitrarily large coefficient triples with
primitive exponent profiles (3,5,11), passing every specified congruence
while landing strictly inside the gap above the candidate eleventh power. -/
theorem fixed_ray_primitive_profiles (k m H : ℕ) (hm : Odd m) :
    ∃ a b c d : ℕ, H<a ∧ H<b ∧ H<c ∧ 0<d ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      a.Coprime m ∧ b.Coprime m ∧ c.Coprime m ∧ Odd a ∧ Even b ∧ Odd c ∧
      primitiveComposite a ∧ primitiveComposite b ∧ primitiveComposite c ∧
      c^11 < a^3+b^5 ∧ a^3+b^5 < (c+1)^11 ∧ a^3+b^5 ≡ c^11 [MOD 2^k*m] ∧
      (a:ℚ)*(1/(d:ℚ))^2+(b:ℚ)*(256/(d:ℚ))^2=c ∧
      ∀ q : ℕ, q.Prime → (q∣a → IsSquare ((b:ZMod q)*c)) ∧
        (q∣b → IsSquare ((a:ZMod q)*c)) ∧ (q∣c → IsSquare (-((a:ZMod q)*b))) := by
  have hmpos := hm.pos
  have cop2 : (2:ℕ).Coprime m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  let P := 2^(k+1)
  have hP : 0<P := pow_pos (by decide) _
  obtain ⟨s,hs,hsbig,_⟩ := Nat.exists_prime_gt_modEq_one (m+2) (by decide : 2≠0)
  have sm : s.Coprime m := hs.coprime_iff_not_dvd.mpr
    (fun h => (show m<s by omega).not_ge (Nat.le_of_dvd hmpos h))
  have s2 : s.Coprime 2 := hs.coprime_iff_not_dvd.mpr
    (fun h => (show 2<s by omega).not_ge (Nat.le_of_dvd (by decide) h))
  let M := m*s^2
  have hM : 0<M := Nat.mul_pos hmpos (pow_pos hs.pos _)
  have ms := sm.symm.pow_right 2
  have copP : P.Coprime M := (cop2.mul_right (s2.symm.pow_right 2)).pow_left _
  have mM : m∣M := dvd_mul_right _ _
  have sM : s^2∣M := dvd_mul_left _ _
  obtain ⟨bseed,sd₁,sd₂⟩ := Nat.chineseRemainder ms (2^24) 1
  obtain ⟨b,bH,bP,bM,bpp,bpow⟩ := rich_crt_lift hP hM copP 0 bseed H
  have bm := (bM.of_dvd mM).trans sd₁
  have bs := (bM.of_dvd sM).trans sd₂
  have bp : 0<b := by omega
  have bmco : b.Coprime m := by rw [Nat.Coprime,bm.gcd_eq]; exact (cop2.pow_left _).gcd_eq_one
  have bsco : b.Coprime (s^2) := by simp [Nat.Coprime,bs.gcd_eq]
  have Mbc := (bmco.mul_right bsco).symm
  have Pb := Nat.modEq_zero_iff_dvd.mp bP
  have twoB : 2∣b := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans Pb
  obtain ⟨cseed,sc₁,sc₂⟩ := Nat.chineseRemainder ms (2^11) 1
  let width := 1+M*b
  obtain ⟨c,cH,cM,cb,cpp,cpow⟩ := rich_crt_lift hM bp Mbc cseed 1
    (3+H+s+65536*b+(64*width)^3)
  have cm := (cM.of_dvd mM).trans sc₁
  have cs := (cM.of_dvd sM).trans sc₂
  have cbco : c.Coprime b := by simp [Nat.Coprime,cb.gcd_eq]
  have cmco : c.Coprime m := by rw [Nat.Coprime,cm.gcd_eq]; exact (cop2.pow_left _).gcd_eq_one
  have oc : Odd c := Nat.odd_iff.mpr (cb.of_dvd twoB)
  let L := Nat.nthRoot 3 (c^4)
  obtain ⟨dseed,sdm,sds⟩ := Nat.chineseRemainder ms (2^15) (256+s)
  obtain ⟨d,dlo,dhi,dM,db⟩ := near_crt_lift hM bp Mbc dseed 1 (L+1)
  have dm := (dM.of_dvd mM).trans sdm
  have ds := (dM.of_dvd sM).trans sds
  let a := c*d^2-65536*b
  have window := fixed_ray_power_window (by omega : 2≤c) (by dsimp [width]; omega : 0<width)
    (by omega : (64*width)^3≤c) (by omega : 65536*b≤c) dlo
    (by dsimp only [width]; omega : d≤L+width)
  change a+65536*b=c*d^2 ∧ c<a ∧ _ at window
  obtain ⟨aeq,ca,low,up⟩ := window
  have ab : a ≡ 1 [MOD b] := by
    have z := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left b 65536)
    have h := (Nat.ModEq.refl a).add z
    rw [aeq,add_zero] at h
    simpa using h.symm.trans (cb.mul (db.pow 2))
  have abco : a.Coprime b := by simp [Nat.Coprime,ab.gcd_eq]
  have oa : Odd a := Nat.odd_iff.mpr (ab.of_dvd twoB)
  have acc : a.Coprime c := by
    apply Nat.coprime_of_dvd
    intro q hq hqa hqc
    have qr : q∣a+65536*b := aeq ▸ dvd_mul_of_dvd_left hqc _
    rcases hq.dvd_mul.mp ((Nat.dvd_add_iff_right hqa).mpr qr) with hp | hb
    · have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow (show q∣2^16 from hp))
      exact oc.not_two_dvd_nat (hq2 ▸ hqc)
    · exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqc hb) cbco
  have am : a ≡ 2^40 [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have eqZ := congrArg (fun n : ℕ => (n : ZMod m)) aeq
    have C := (ZMod.natCast_eq_natCast_iff _ _ _).mpr cm
    have B := (ZMod.natCast_eq_natCast_iff _ _ _).mpr bm
    have D := (ZMod.natCast_eq_natCast_iff _ _ _).mpr dm
    push_cast at C B D eqZ ⊢
    rw [C,B,D] at eqZ
    linear_combination eqZ
  have amco : a.Coprime m := by rw [Nat.Coprime,am.gcd_eq]; exact (cop2.pow_left _).gcd_eq_one
  have amods : a ≡ 512*s [MOD s^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have eqZ := congrArg (fun n : ℕ => (n : ZMod (s^2))) aeq
    have C := (ZMod.natCast_eq_natCast_iff _ _ _).mpr cs
    have B := (ZMod.natCast_eq_natCast_iff _ _ _).mpr bs
    have D := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ds
    have S : (s : ZMod (s^2))^2 = 0 := by
      rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    push_cast at C B D eqZ ⊢
    rw [C,B,D] at eqZ
    linear_combination eqZ + S
  have sda : s∣a := (amods.dvd_iff (dvd_pow_self s two_ne_zero)).mpr (dvd_mul_left _ _)
  have sqnot : ¬s^2∣a := by
    intro h
    have wrong := (amods.dvd_iff (dvd_refl _)).mp h
    rw [pow_two,mul_comm 512 s,Nat.mul_dvd_mul_iff_left hs.pos] at wrong
    exact (hs.coprime_iff_not_dvd.mp s2) (hs.dvd_of_dvd_pow (show s∣2^9 from wrong))
  have apow (x e : ℕ) (he : 2≤e) (hh : a=x^e) : False := by
    have sd := hs.dvd_of_dvd_pow (hh ▸ sda)
    exact sqnot (hh ▸ (pow_dvd_pow_of_dvd sd 2).trans (pow_dvd_pow x he))
  have app : ¬ IsPrimePow a := by
    rintro ⟨v,e,hv,he,hh⟩
    by_cases hge : 2≤e
    · exact apow v e hge hh.symm
    have h := show e=1 by omega
    rw [h,pow_one] at hh
    subst v
    have := (Nat.prime_dvd_prime_iff_eq hs (Nat.prime_iff.mpr hv)).mp sda
    omega
  have eq₂ : a^3+b^5 ≡ c^11 [MOD 2^k] := by
    have hdiv : 2^k ∣ b := (pow_dvd_pow 2 (by omega : k≤k+1)).trans Pb
    have left := ((ab.of_dvd hdiv).pow 3).add ((Nat.modEq_zero_iff_dvd.mpr hdiv).pow 5)
    simpa using left.trans (by simpa using ((cb.of_dvd hdiv).pow 11).symm)
  have eqm : a^3+b^5 ≡ c^11 [MOD m] := by
    have left := (am.pow 3).add (bm.pow 5)
    exact left.trans (by simpa using (cm.pow 11).symm)
  have dp : 0<d := by omega
  obtain ⟨ray,squares⟩ := fixed_ray_conic_tests dp oa aeq
  exact ⟨a,b,c,d,by omega,bH,by omega,dp,abco,acc,cbco.symm,amco,bmco,cmco,oa,
    even_iff_two_dvd.mpr twoB,oc,⟨app,apow⟩,⟨bpp,bpow⟩,⟨cpp,cpow⟩,low,up,
    (Nat.modEq_and_modEq_iff_modEq_mul (cop2.pow_left k)).mp ⟨eq₂,eqm⟩,ray,squares⟩

end BealLayers

namespace BealLayers

/-- A base with no proper-power representation gives a single prime
exponent to its pth power. -/
theorem prime_profile_of_nontower {a j p : ℕ}
    (noPower : ∀ u e : ℕ, 2≤e → a ≠ u^e) (hj : j.Prime) (hp : p.Prime) :
    (∃ u : ℕ, a^j=u^p) ↔ p=j := by
  refine ⟨?_,fun he => ⟨a,he ▸ rfl⟩⟩
  rintro ⟨u,hu⟩
  by_contra h
  have co := hj.coprime_iff_not_dvd.mpr (fun he => h ((Nat.prime_dvd_prime_iff_eq hj hp).mp he).symm)
  obtain ⟨w,hw,_⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hj.ne_zero) hu
  exact noPower w p hp.two_le (by simpa [co.gcd_eq_one] using hw)

private theorem unit_at_eleven_ramified_tests {a b : ℕ} (hab : a.Coprime b) (h11 : ¬11∣a)
    {p k : ℕ} (hp : p.Prime) (hk : p^k ∣ 11) (ha : p∣a) :
    b^(p-1) ≡ 1 [MOD p^(k+1)] := by
  by_cases hz : k=0
  · subst k
    have hb := (hab.coprime_dvd_left ha).symm
    simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient hb
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : (11:ℕ).Prime)).mp
      ((dvd_pow_self p hz).trans hk)
    exact (h11 (he ▸ ha)).elim

/-- Arbitrary prescribed modulus, primitive exact exponent profiles, a
fixed rational conic ray, all primewise square and ramified obstructions,
and the exact eleventh-root floor are compatible with strict failure of
the integer equality. This theorem makes no assertion of an exact Beal point. -/
theorem finite_congruences_on_fixed_ray (M H : ℕ) (hM : M≠0) :
    ∃ a b c d : ℕ,
      H<a ∧ H<b ∧ H<c ∧ 0<d ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      a.Coprime 165 ∧ b.Coprime 165 ∧ c.Coprime 165 ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ M → ¬ p ∣ a*b*c) ∧
      Odd a ∧ Even b ∧ Odd c ∧ primitiveComposite a ∧ primitiveComposite b ∧ primitiveComposite c ∧
      Nat.nthRoot 11 (a^3+b^5)=c ∧ c^11 < a^3+b^5 ∧
      a^3+b^5 ≡ c^11 [MOD M] ∧
      (a:ℚ)*(1/(d:ℚ))^2+(b:ℚ)*(256/(d:ℚ))^2=c ∧
      (∀ q : ℕ, q.Prime → (q∣a → IsSquare ((b:ZMod q)*c)) ∧
        (q∣b → IsSquare ((a:ZMod q)*c)) ∧ (q∣c → IsSquare (-((a:ZMod q)*b)))) ∧
      (∀ p k : ℕ, p.Prime → p^k∣11 →
        (p∣a → b^(p-1) ≡ 1 [MOD p^(k+1)]) ∧
        (p∣b → a^(p-1) ≡ 1 [MOD p^(k+1)])) ∧
      ∀ p : ℕ, p.Prime →
        ((∃ x : ℕ, a^3=x^p) ↔ p=3) ∧
        ((∃ y : ℕ, b^5=y^p) ↔ p=5) ∧
        ((∃ z : ℕ, c^11=z^p) ↔ p=11) := by
  obtain ⟨k,m,hm,hmEq⟩ := Nat.exists_eq_two_pow_mul_odd hM
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,hbc,am,bm,cm,oa,eb,oc,pa,pb,pc,
    low,upper,congr,ray,squares⟩ :=
      fixed_ray_primitive_profiles k (165*m) H ((by decide : Odd (165:ℕ)).mul hm)
  have d165 : 165∣165*m := dvd_mul_right _ _
  have d11 : 11∣165*m := (by decide : 11∣165).trans d165
  have n11 (n : ℕ) (hn : n.Coprime (165*m)) : ¬11∣n :=
    fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<11) h d11) hn
  have oddLocal (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hpm : p∣M) : ¬p∣a*b*c := by
    rw [hmEq] at hpm
    have nom : ¬p∣2^k := fun he => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow he))
    have hpm' : p∣165*m := dvd_mul_of_dvd_right ((hp.dvd_mul.mp hpm).resolve_left nom) _
    exact fun h => (Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpm') ((am.mul_left bm).mul_left cm)
  have coMod : M∣2^k*(165*m) := by
    rw [hmEq]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  refine ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,hbc,am.coprime_dvd_right d165,bm.coprime_dvd_right d165,
    cm.coprime_dvd_right d165,oddLocal,oa,eb,oc,pa,pb,pc,Nat.nthRoot_eq_of_le_of_lt low.le upper,
    low,congr.of_dvd coMod,ray,squares,?_,?_⟩
  · intro p k hp hk
    exact ⟨unit_at_eleven_ramified_tests hab (n11 a am) hp hk,
      unit_at_eleven_ramified_tests hab.symm (n11 b bm) hp hk⟩
  · intro p hp
    exact ⟨prime_profile_of_nontower pa.2 (by decide) hp,prime_profile_of_nontower pb.2 (by decide) hp,
      prime_profile_of_nontower pc.2 (by decide) hp⟩

end BealLayers
