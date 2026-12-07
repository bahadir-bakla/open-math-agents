import BealFrey
import BealRayScale

/-! Quadratic twists under changes of scale and traces on the positive rational layers. -/

namespace BealLayers

/-- Character trace of the reduced Frey cubic. At every good odd prime
this is the trace p+1 minus the number of rational points. -/
def freyCharacterTrace {p : ℕ} [Fact p.Prime] (x y : ZMod p) : ℤ :=
  -∑ u : ZMod p, quadraticChar (ZMod p) (u*(u-x)*(u+y))

theorem frey_count_character_sum {p : ℕ} [Fact p.Prime] (p2 : p≠2) (x y : ZMod p) :
    (p:ℤ)+1-freyCount x y=freyCharacterTrace x y := by
  classical
  let F (u : ZMod p) := u*(u-x)*(u+y)
  have char := (ZMod.ringChar_zmod_n p).trans_ne p2
  have fibers (u : ZMod p) : (∑ v : ZMod p, if v^2=F u then (1:ℤ) else 0) =
      quadraticChar (ZMod p) (F u)+1 := by
    have q := quadraticChar_card_sqrts char (F u)
    rw [Set.toFinset_ofPred,Finset.card_filter] at q
    push_cast at q
    exact q
  have count : (freyCount x y : ℤ) = 1 + ∑ u : ZMod p, (quadraticChar (ZMod p) (F u)+1) := by
    unfold freyCount
    rw [Finset.card_filter]
    push_cast
    congr 1
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun u _ => fibers u)
  rw [count,Finset.sum_add_distrib]
  simp [freyCharacterTrace,F,ZMod.card]; ring

theorem frey_good_trace_character {p : ℕ} [Fact p.Prime] (p2 : p≠2) (x y : ZMod p)
    (good : (freyModel x y).Δ≠0) :
    (p:ℤ)+1-Nat.card (freyModel x y).toAffine.Point=freyCharacterTrace x y := by
  rw [frey_count_correct x y good,frey_count_character_sum p2]

/-- On any ray the Frobenius character trace changes by the quadratic
character of its dilation. The same formula holds for the elementary
character sum even on singular reductions. -/
theorem frey_trace_under_dilation {p : ℕ} [Fact p.Prime] (x y k : ZMod p) (kn : k≠0) :
    freyCharacterTrace (k*x) (k*y) = quadraticChar (ZMod p) k * freyCharacterTrace x y := by
  let χ := quadraticChar (ZMod p)
  have changevar := Equiv.sum_comp (Equiv.mulLeft₀ k kn) (fun u : ZMod p => χ (u*(u-k*x)*(u+k*y)))
  have cubic (u : ZMod p) : (k*u)*(k*u-k*x)*(k*u+k*y)=k^3*(u*(u-x)*(u+y)) := by ring
  have q3 : χ (k^3)=χ k := by rw [map_pow,pow_succ,quadraticChar_sq_one kn,one_mul]
  unfold freyCharacterTrace
  change -(∑ u : ZMod p, χ (u*(u-k*x)*(u+k*y)))=χ k * -(∑ u : ZMod p, χ (u*(u-x)*(u+y)))
  rw [←changevar]
  change -(∑ u : ZMod p, χ (k*u*(k*u-k*x)*(k*u+k*y)))=_
  simp_rw [cubic,map_mul,q3]
  rw [←Finset.mul_sum]; ring

/-- Even lcm fixes the good-prime traces for all lifts of the same ray,
away from primes dividing either scale. -/
theorem trace_fixed_on_even_scale_family {p : ℕ} [Fact p.Prime] {U V W D E i j r : ℕ}
    (hu : 0<U) (hv : 0<V) (hw : 0<W) (hd : 0<D) (he : 0<E)
    (l : RayScale U V W i j r D) (l' : RayScale U V W i j r E)
    (ev : Even (i.lcm (j.lcm r))) (d0 : (D:ZMod p)≠0) (e0 : (E:ZMod p)≠0) :
    freyCharacterTrace ((D:ZMod p)*(U:ZMod p)) ((D:ZMod p)*(V:ZMod p)) =
      freyCharacterTrace ((E:ZMod p)*(U:ZMod p)) ((E:ZMod p)*(V:ZMod p)) := by
  let L := i.lcm (j.lcm r)
  let C := scaleCore L D
  have fix {T : ℕ} (t0 : (T:ZMod p)≠0) (h : ∃ s : ℕ, 0<s ∧ T=C*s^L) :
      freyCharacterTrace ((T:ZMod p)*(U:ZMod p)) ((T:ZMod p)*(V:ZMod p))=
      freyCharacterTrace ((C:ZMod p)*(U:ZMod p)) ((C:ZMod p)*(V:ZMod p)) := by
    obtain ⟨s,_,rfl⟩ := h
    push_cast at t0 ⊢
    have sn := (mul_ne_zero_iff.mp t0).2
    have k : quadraticChar (ZMod p) ((s:ZMod p)^L)=1 := by
      obtain ⟨k,hk⟩ := ev
      have e : L=k+k := hk
      have v : (s:ZMod p)^k≠0 := by intro z; rw [e,pow_add,z,zero_mul] at sn; contradiction
      rw [e,pow_add,←pow_two,quadraticChar_sq_one' v]
    convert (frey_trace_under_dilation ((C:ZMod p)*(U:ZMod p)) ((C:ZMod p)*(V:ZMod p)) ((s:ZMod p)^L) sn).trans
      (by rw [k,one_mul]) using 2 <;> ring
  exact (fix d0 ((all_scales_on_ray hu hv hw hd l D hd).mp l)).trans
    (fix e0 ((all_scales_on_ray hu hv hw hd l E he).mp l')).symm

end BealLayers
