import FormalConjectures.Wikipedia.BealConjecture
import Mathlib

/-! Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- One congruence suffices when its modulus contains one extra copy of
every prime dividing the proposed output. Its witness may be arbitrarily large. -/
theorem power_iff_support_congruence {N m r : ℕ} (hN : 0 < N)
    (covers : ∀ p ∈ N.primeFactors, p ∣ m) :
    (∃ c : ℕ, N = c^r) ↔ ∃ x : ℕ, x^r ≡ N [MOD N*m] := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc ▸ Nat.ModEq.refl _⟩
  · rintro ⟨x, eq⟩
    obtain ⟨t, ht⟩ : N ∣ x^r := (eq.dvd_iff (dvd_mul_right N m)).mpr dvd_rfl
    have small : t ≡ 1 [MOD m] := Nat.ModEq.mul_left_cancel' hN.ne' (by simpa only [mul_one, ← ht] using eq)
    have co : N.Coprime t := Nat.coprime_of_dvd' fun p hp pn pt =>
      (small.dvd_iff (covers p (Nat.mem_primeFactors.mpr ⟨hp, pn, hN.ne'⟩))).mp pt
    exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) ht.symm

theorem power_iff_radical_congruence {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∃ x : ℕ, x^r ≡ N [MOD N * ∏ p ∈ N.primeFactors, p] :=
  power_iff_support_congruence hN fun _ hp => Finset.dvd_prod_of_mem id hp

theorem power_iff_square_congruence {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∃ x : ℕ, x^r ≡ N [MOD N^2] := by
  simpa only [pow_two] using (power_iff_support_congruence (r := r) hN fun _ hp => Nat.dvd_of_mem_primeFactors hp)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- One digit beyond the order of the output determines the exact order of any
integer representative of a local power root. -/
theorem multiplicity_of_root_congruence {N p r x : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hx : x^r ≡ N [MOD p^(N.factorization p + 1)]) :
    N.factorization p = r * x.factorization p := by
  let e := N.factorization p
  have cut : ¬ p^(e+1) ∣ x^r := fun dv => Nat.pow_succ_factorization_not_dvd hN.ne' hp ((hx.dvd_iff dvd_rfl).mp dv)
  have xnz : x^r ≠ 0 := fun hz => cut (hz ▸ dvd_zero _)
  have low : e ≤ (x^r).factorization p :=
    (hp.pow_dvd_iff_le_factorization xnz).mp ((hx.dvd_iff (pow_dvd_pow p (Nat.le_succ e))).mpr
      ((hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl))
  have high : ¬ e+1 ≤ (x^r).factorization p :=
    fun h => cut ((hp.pow_dvd_iff_le_factorization xnz).mpr h)
  have eq : e = (x^r).factorization p := by omega
  simpa only [e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using eq

theorem power_iff_precision_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors,
       ∃ x : ℕ, x^r ≡ N [MOD p^(N.factorization p + 1)] := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    exact ⟨c, Nat.ModEq.refl _⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    obtain ⟨x,hx⟩ := roots p hp
    exact ⟨x.factorization p, multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩

/-- At every lower precision the zero residue passes, even at a prime whose
order rules out an integer root. -/
theorem zero_root_below_output_order {N p r k : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hr : 0 < r) (hk : k ≤ N.factorization p) : 0^r ≡ N [MOD p^k] := by
  rw [zero_pow hr.ne']
  exact ((hp.pow_dvd_iff_le_factorization hN.ne').mpr hk).zero_modEq_nat

theorem nonpower_has_precision_witness {N r : ℕ} (hN : 0 < N) (no : ¬∃ c : ℕ, N = c^r) :
    ∃ p ∈ N.primeFactors, ¬ r ∣ N.factorization p ∧
      ∀ x : ℕ, ¬ x^r ≡ N [MOD p^(N.factorization p+1)] := by
  have hm := mt (power_iff_factorization hN).2 no
  push_neg at hm
  obtain ⟨p,hp,mark⟩ := hm
  exact ⟨p,hp,mark,fun x hx => mark ⟨x.factorization p,
    multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩⟩

end BealLayers.LocalGlobal

/-! Reconstruction of natural power roots from chosen p-adic branches. -/

namespace BealLayers.RootGluing

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

abbrev Branches := (p : Nat.Primes) → ℤ_[p.val]

def modulus (L : List Nat.Primes) (k : Nat.Primes → ℕ) : ℕ :=
  (L.map fun p => p.val ^ k p).prod

private theorem prime_powers_pairwise (L : List Nat.Primes) (hL : L.Nodup)
    (k : Nat.Primes → ℕ) :
    L.Pairwise (fun p q => (p.val ^ k p).Coprime (q.val ^ k q)) := by
  apply hL.pairwise_of_forall_ne
  intro p _ q _ hpq
  exact ((Nat.coprime_primes p.property q.property).mpr
    (fun e => hpq (Subtype.ext e))).pow (k p) (k q)

private noncomputable def residue (z : Branches) (k : Nat.Primes → ℕ) (p : Nat.Primes) : ℕ :=
  (PadicInt.toZModPow (k p) (z p)).val

/-- The least nonnegative CRT representative for the chosen local roots
at independently assigned prime-power precisions. -/
noncomputable def representative (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) : ℕ :=
  (Nat.chineseRemainderOfList (residue z k) (fun p => p.val ^ k p) L
    (prime_powers_pairwise L hL k)).val

theorem representative_spec (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) :
    representative L hL z k < modulus L k ∧
    ∀ p ∈ L, ((representative L hL z k : ℕ) : ZMod (p.val ^ k p)) =
      PadicInt.toZModPow (k p) (z p) := by
  constructor
  · exact Nat.chineseRemainderOfList_lt_prod _ _ _ _ fun p _ => pow_ne_zero _ p.property.ne_zero
  · intro p hp
    have e := (Nat.chineseRemainderOfList (residue z k) (fun q => q.val ^ k q) L
        (prime_powers_pairwise L hL k)).prop p hp
    calc
      _ = ((residue z k p : ℕ) : ZMod (p.val ^ k p)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
      _ = _ := ZMod.natCast_zmod_val _

/-- The full product divides the exact integer error of the reconstructed root. -/
theorem modulus_dvd_power_error (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r : ℕ}
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val])) :
    (modulus L k : ℤ) ∣ (N : ℤ) - (representative L hL z k : ℤ)^r := by
  have congruence : (representative L hL z k)^r ≡ N [MOD modulus L k] := by
    apply (Nat.modEq_list_map_prod_iff (s := fun p : Nat.Primes => p.val ^ k p)
      (prime_powers_pairwise L hL k)).mpr
    intro p hp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, (representative_spec L hL z k).2 p hp,
      ← map_pow, roots p hp, map_natCast]
  exact_mod_cast Nat.modEq_iff_dvd.mp congruence

/-- An Archimedean error smaller than the CRT modulus turns the finite
precisions into a unique positive natural root. -/
theorem crt_height_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val]))
    (gap : |(N : ℤ) - (representative L hL z k : ℤ)^r| < (modulus L k : ℤ)) :
    (representative L hL z k)^r = N ∧ ∃! c : ℕ, 0 < c ∧ c^r = N := by
  have zero := Int.eq_zero_of_abs_lt_dvd (modulus_dvd_power_error L hL z k roots) gap
  have e : (representative L hL z k)^r = N := by
    exact_mod_cast (sub_eq_zero.mp zero).symm
  refine ⟨e, representative L hL z k, ⟨?_, e⟩, ?_⟩
  · by_contra! h
    have hz : representative L hL z k = 0 := by omega
    rw [hz, zero_pow hr.ne'] at e
    omega
  · intro c hc
    exact Nat.pow_left_injective hr.ne' (hc.2.trans e.symm)

def agreesAt (S : Set Nat.Primes) (z : Branches) (b n : ℕ) : Prop :=
  ∀ p ∈ S, PadicInt.toZModPow n (z p) = PadicInt.toZModPow n (b : ℤ_[p.val])

private theorem agreesAt_mono {S : Set Nat.Primes} {z : Branches} {b n m : ℕ}
    (h : m ≤ n) (hn : agreesAt S z b n) : agreesAt S z b m := by
  intro p hp
  have e := congrArg (ZMod.cast : ZMod (p.val ^ n) → ZMod (p.val ^ m)) (hn p hp)
  simpa only [PadicInt.cast_toZModPow m n h] using e

/-- Bounded representatives at every precision are equivalent to one natural
number realizing all the chosen p-adic branches exactly. -/
theorem bounded_approximants_iff (S : Set Nat.Primes) (z : Branches) (B : ℕ) :
    (∀ n : ℕ, ∃ b ≤ B, agreesAt S z b n) ↔
      ∃ b ≤ B, ∀ p ∈ S, z p = (b : ℤ_[p.val]) := by
  classical
  constructor
  · intro H
    by_contra none
    have excludes (b : Fin (B+1)) : ∃ n, ¬ agreesAt S z b.val n := by
      by_contra! all
      apply none
      refine ⟨b.val, by omega, fun p hp => PadicInt.ext_of_toZModPow.mp ?_⟩
      exact fun n => all n p hp
    choose n hn using excludes
    let maxN := Finset.univ.sup n
    obtain ⟨b, hb, hmax⟩ := H maxN
    let t : Fin (B+1) := ⟨b, by omega⟩
    exact hn t (agreesAt_mono (Finset.le_sup (s := Finset.univ) (f := n)
      (Finset.mem_univ t)) hmax)
  · rintro ⟨b, hb, h⟩ n
    exact ⟨b, hb, fun p hp => congrArg (PadicInt.toZModPow n) (h p hp)⟩

private theorem representative_smallest (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {b : ℕ}
    (hmatch : ∀ p ∈ L, PadicInt.toZModPow (k p) (z p) = (b : ZMod (p.val ^ k p))) :
    representative L hL z k ≤ b := by
  have all : b ≡ representative L hL z k [MOD modulus L k] := by
    apply (Nat.modEq_list_map_prod_iff (s := fun p : Nat.Primes => p.val ^ k p)
      (prime_powers_pairwise L hL k)).mpr
    intro p hp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    exact ((representative_spec L hL z k).2 p hp |>.trans (hmatch p hp)).symm
  have eq : b % modulus L k = representative L hL z k % modulus L k := all
  rw [Nat.mod_eq_of_lt (representative_spec L hL z k).1] at eq
  rw [← eq]
  exact Nat.mod_le _ _

/-- Once the derivative is nonzero at the selected precision, the residue
of an integral power root distinguishes its exact p-adic branch. -/
theorem local_branch_of_derivative {p : ℕ} [Fact p.Prime] (k : ℕ)
    {z : ℤ_[p]} {b N r : ℕ} (zp : z^r = (N : ℤ_[p])) (bp : b^r = N)
    (res : PadicInt.toZModPow k z = (b : ZMod (p^k)))
    (sep : ¬ p^k ∣ r*b^(r-1)) : z = (b : ℤ_[p]) := by
  let D := r*b^(r-1)
  have size : (p : ℝ)^(-(k : ℤ)) < ‖(D : ℤ_[p])‖ := by
    apply lt_of_not_ge
    intro h
    apply sep
    have hd := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (k := (D : ℤ)) (n := k)).mp
      (by simpa only [Int.cast_natCast] using h)
    exact_mod_cast hd
  have distance : ‖z - (b : ℤ_[p])‖ ≤ (p : ℝ)^(-(k : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, res, sub_self]
  let F : Polynomial ℤ_[p] := Polynomial.X^r - Polynomial.C (N : ℤ_[p])
  have root (x : ℤ_[p]) : F.aeval x = x^r-(N : ℤ_[p]) := by simp [F]
  have db : F.derivative.aeval (b : ℤ_[p]) = (D : ℤ_[p]) := by
    simp [F, D, Polynomial.derivative_X_pow]
  have rb : F.aeval (b : ℤ_[p]) = 0 := by
    rw [root, ← Nat.cast_pow, bp, sub_self]
  have normD : 0 < ‖(D : ℤ_[p])‖ := (norm_nonneg _).trans_lt (distance.trans_lt size)
  obtain ⟨w, _, _, _, unique⟩ := hensels_lemma (F := F) (a := (b : ℤ_[p]))
    (by rw [rb, norm_zero, db]; exact sq_pos_of_pos normD)
  exact (unique z (by rw [root, zp, sub_self]) (by rw [db]; exact distance.trans_lt size)).trans
    (unique _ rb (by rw [sub_self, norm_zero, db]; exact normD)).symm

/-- With one sufficiently large collection of prime-power precisions, checking
the size of the *computed* CRT representative decides whether all the given
local roots are the same natural power root of height at most H. -/
theorem finite_exact_branch_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r H : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val]))
    (outsize : N < modulus L k) (boxsize : H^r < modulus L k)
    (separate : ∀ p ∈ L, r*H^(r-1) < p.val^(k p)) :
    representative L hL z k ≤ H ↔
      ∃ b ≤ H, b^r = N ∧ ∀ p ∈ L, z p = (b : ℤ_[p.val]) := by
  constructor
  · intro inside
    let c := representative L hL z k
    have cp : c^r < modulus L k := (Nat.pow_le_pow_left inside r).trans_lt boxsize
    have g : |(N : ℤ) - (c : ℤ)^r| < (modulus L k : ℤ) := by
      have h1 : (N : ℤ) < (modulus L k : ℤ) := by exact_mod_cast outsize
      have h2 : (c : ℤ)^r < (modulus L k : ℤ) := by exact_mod_cast cp
      have h3 : 0 ≤ (c : ℤ)^r := by positivity
      rw [abs_lt]
      omega
    have e : c^r = N := (crt_height_gluing L hL z k hN hr roots g).1
    have hc : 0 < c := by
      by_contra! h
      have hz : c = 0 := by omega
      rw [hz, zero_pow hr.ne'] at e
      omega
    refine ⟨c, inside, e, ?_⟩
    intro p hp
    apply local_branch_of_derivative (k p) (roots p hp) e ((representative_spec L hL z k).2 p hp).symm
    exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hr (pow_pos hc _))
      ((Nat.mul_le_mul_left r (Nat.pow_le_pow_left inside _)).trans_lt (separate p hp))
  · rintro ⟨b, hb, _, branches⟩
    apply (representative_smallest L hL z k (b := b) ?_).trans hb
    intro p hp
    rw [branches p hp, map_natCast]

/-- A sufficient number of base-p digits, computed from integer input alone. -/
def separatingPrecision (N r H : ℕ) (p : Nat.Primes) : ℕ :=
  Nat.log p.val (max N (max (H^r) (r*H^(r-1)))) + 1

theorem logarithmic_branch_test (L : List Nat.Primes) (nonempty : L ≠ [])
    (hL : L.Nodup) (z : Branches) {N r H : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val])) :
    representative L hL z (separatingPrecision N r H) ≤ H ↔
      ∃ b ≤ H, b^r = N ∧ ∀ p ∈ L, z p = (b : ℤ_[p.val]) := by
  let k := separatingPrecision N r H
  let T := max N (max (H^r) (r*H^(r-1)))
  have digits (p : Nat.Primes) : T < p.val ^ k p :=
    Nat.lt_pow_succ_log_self p.property.one_lt T
  have total : T < modulus L k := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil L nonempty
    apply (digits p).trans_le
    apply List.single_le_prod ?_ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.one_le_pow _ _ q.property.pos
  exact finite_exact_branch_gluing L hL z k hN hr roots
    ((le_max_left ..).trans_lt total)
    (((le_max_left ..).trans (le_max_right ..)).trans_lt total)
    (fun p _ => ((le_max_right ..).trans (le_max_right ..)).trans_lt (digits p))

/-- Even for an actual integer power, the plus branch at one place and the
minus branch at another cannot be the same signed integer when a is positive. -/
theorem mixed_sign_branches (p q : Nat.Primes) {a : ℕ} (ha : 0 < a) (d : ℕ) :
    (a : ℤ_[p.val])^(2*d) = ((a^(2*d) : ℕ) : ℤ_[p.val]) ∧
    (-(a : ℤ_[q.val]))^(2*d) = ((a^(2*d) : ℕ) : ℤ_[q.val]) ∧
    ¬ ∃ c : ℤ, (c : ℤ_[p.val]) = (a : ℤ_[p.val]) ∧
      (c : ℤ_[q.val]) = -(a : ℤ_[q.val]) := by
  refine ⟨by push_cast; rfl, ?_, ?_⟩
  · push_cast
    simp [pow_mul]
  · rintro ⟨c, hp, hq⟩
    have plus : c = (a : ℤ) := by exact_mod_cast hp
    have minus : c = -(a : ℤ) := by
      apply Int.cast_injective (α := ℤ_[q.val])
      simpa only [Int.cast_neg, Int.cast_natCast] using hq
    omega

end BealLayers.RootGluing

/-! Exact derivative valuations for selecting a common CRT branch. -/
namespace BealLayers.RootGluing

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- This value is determined by the input exponent and target alone. If b^r=N,
it is the exact p-adic valuation of the derivative of X^r-N at b. -/
def derivativeOrder (N r p : ℕ) : ℕ :=
  r.factorization p + (r-1) * (N.factorization p / r)

theorem derivative_factorization {N r b : ℕ} (p : ℕ) (hr : 0 < r) (hb : 0 < b) (eq : b^r=N) :
    (r*b^(r-1)).factorization p = derivativeOrder N r p := by
  have val : N.factorization p = r*b.factorization p := by
    rw [← eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  simp [derivativeOrder, val, Nat.factorization_mul hr.ne' (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hr]

/-- One residue digit beyond the derivative valuation separates the selected
branch from the other roots, even at a prime dividing the exponent. -/
theorem branch_iff_residue {p : ℕ} [hp : Fact p.Prime] {b N r k : ℕ}
    (hr : 0 < r) (hb : 0 < b) {z : ℤ_[p]} (zp : z^r=(N : ℤ_[p])) (bp : b^r=N)
    (digits : derivativeOrder N r p < k) :
    z = (b : ℤ_[p]) ↔ PadicInt.toZModPow k z = (b : ZMod (p^k)) := by
  constructor
  · rintro rfl
    exact map_natCast _ _
  · intro res
    apply local_branch_of_derivative k zp bp res
    rw [hp.out.pow_dvd_iff_le_factorization (Nat.mul_pos hr (pow_pos hb _)).ne',
      derivative_factorization p hr hb bp]
    omega

/-- The global height gap and one extra p-adic digit beyond the input's
derivative valuation at each chosen prime certify the exact common root. -/
theorem valuation_precision_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val]))
    (gap : |(N : ℤ) - (representative L hL z k : ℤ)^r| < (modulus L k : ℤ))
    (digits : ∀ p ∈ L, derivativeOrder N r p.val < k p) :
    (representative L hL z k)^r = N ∧
      ∀ p ∈ L, z p = (representative L hL z k : ℤ_[p.val]) := by
  have e := (crt_height_gluing L hL z k hN hr roots gap).1
  have hpos : 0 < representative L hL z k := by
    by_contra! h
    have hz : representative L hL z k = 0 := by omega
    rw [hz, zero_pow hr.ne'] at e
    omega
  refine ⟨e, fun p hp => (branch_iff_residue hr hpos (roots p hp) e (digits p hp)).mpr ?_⟩
  exact ((representative_spec L hL z k).2 p hp).symm

end BealLayers.RootGluing

namespace BealLayers.PadicMotion
open Polynomial

variable {p:ℕ} [Fact p.Prime]

/-- The Hensel neighborhood on one marked power layer, including points
where the residue characteristic divides the exponent. -/
theorem lift_power_layer (a t:ℤ_[p]) (r:ℕ)
    (close : ‖a^r-t‖ < ‖(r:ℤ_[p])*a^(r-1)‖^2) :
    ∃! x:ℤ_[p], x^r=t ∧ ‖x-a‖ < ‖(r:ℤ_[p])*a^(r-1)‖ := by
  let F : (ℤ_[p])[X] := X^r-C t
  have ev (x:ℤ_[p]) : F.aeval x=x^r-t := by simp [F]
  have der (x:ℤ_[p]) : F.derivative.aeval x=(r:ℤ_[p])*x^(r-1) := by
    simp [F,Polynomial.derivative_X_pow]
  obtain ⟨x,h,dist,_,unique⟩ := hensels_lemma (F:=F) (a:=a) (by rwa [ev,der])
  refine ⟨x,⟨sub_eq_zero.mp ((ev x).symm.trans h),by rwa [der] at dist⟩,?_⟩
  rintro y ⟨e,d⟩
  exact unique y (by rw [ev,e,sub_self]) (by rwa [der])

/-- At finitely many primes at once, one unbounded family of *integer* input
pairs has genuine p-adic output roots, even at primes dividing the exponent. -/
theorem local_output_at_marked_prime {A i j r:ℕ} (ip:0 < i) (rp:0 < r)
    (mult:p*r^2∣A) :
    ∃! z:ℤ_[p], z^r=(A:ℤ_[p])^i+(((A+1)^r:ℕ):ℤ_[p])^j ∧
      ‖z-((A+1:ℕ):ℤ_[p])^j‖ < ‖(r:ℤ_[p])‖ := by
  have pA : p∣A := (dvd_mul_right ..).trans mult
  have pnext : ¬p∣A+1 := by
    intro d
    exact (Fact.out (p:=p.Prime)).not_dvd_one ((Nat.dvd_add_iff_right pA).mpr d)
  have next : ‖((A+1:ℕ):ℤ_[p])‖=1 := PadicInt.norm_natCast_eq_one_iff.mpr
    ((Fact.out (p:=p.Prime)).coprime_iff_not_dvd.mpr pnext)
  have rn : 0<‖(r:ℤ_[p])‖^2 := pow_pos (norm_pos_iff.mpr (by exact_mod_cast rp.ne')) _
  obtain ⟨k,hk⟩:=mult
  have bound : ‖(A:ℤ_[p])‖ < ‖(r:ℤ_[p])‖^2 := calc
    _ = ‖(p:ℤ_[p])‖*‖(r:ℤ_[p])‖^2*‖(k:ℤ_[p])‖ := by rw [hk]; push_cast; simp [norm_mul]
    _ ≤ ‖(p:ℤ_[p])‖*‖(r:ℤ_[p])‖^2*1 := by gcongr; apply PadicInt.norm_le_one
    _ < _ := by
      rw [mul_one]
      exact mul_lt_of_lt_one_left rn (PadicInt.norm_natCast_lt_one_iff.mpr dvd_rfl)
  have powbd : ‖(A:ℤ_[p])^i‖ < ‖(r:ℤ_[p])‖^2 := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (PadicInt.norm_le_one _) ip.ne').trans_lt bound
  let v:=((A+1:ℕ):ℤ_[p])^j
  let T:=(A:ℤ_[p])^i+(((A+1)^r:ℕ):ℤ_[p])^j
  have der : ‖(r:ℤ_[p])*v^(r-1)‖=‖(r:ℤ_[p])‖ := by simp only [v,norm_mul,norm_pow,next,one_pow,mul_one]
  have close : ‖v^r-T‖ < ‖(r:ℤ_[p])*v^(r-1)‖^2 := by
    rw [der]
    have eq : v^r-T= -(A:ℤ_[p])^i := by dsimp [v,T]; push_cast; rw [←pow_mul,←pow_mul,mul_comm j r]; ring
    rwa [eq,norm_neg]
  simpa only [der,v,T] using lift_power_layer v T r close

theorem finite_prime_sets_admit_layers (S:Finset ℕ) (i j r N:ℕ)
    (ip:0 < i) (jp:0 < j) (rp:0 < r) (primes:∀p∈S,p.Prime) :
    ∃ A B:ℕ, N<A ∧ N<B ∧ A.Coprime B ∧ ∀p∈S, ∀ _hp:Fact p.Prime,
      ∃ C:ℤ_[p], C≠0 ∧ C≠1 ∧ (A:ℤ_[p])^i+(B:ℤ_[p])^j=C^r := by
  let A:=(∏p∈S,p)*r^2*(N+2)
  let B:=(A+1)^r
  have pp:0<∏p∈S,p := Finset.prod_pos fun q h => (primes q h).pos
  have rr:0<r^2 := pow_pos rp _
  have na:N<A := by
    have b:=Nat.mul_le_mul_right (N+2) (show 1≤(∏p∈S,p)*r^2 from Nat.mul_pos pp rr)
    dsimp [A]; omega
  have ab:A<B := by dsimp [B]; exact (Nat.lt_succ_self A).trans_le (Nat.le_self_pow rp.ne' _)
  refine ⟨A,B,na,na.trans ab,(Nat.coprime_self_add_right.mpr (by simp)).pow_right r,?_⟩
  intro q h fact
  letI:Fact q.Prime:=fact
  have dv:q*r^2∣A := (mul_dvd_mul (Finset.dvd_prod_of_mem (fun n:ℕ => n) h) (dvd_refl (r^2))).trans (dvd_mul_right ..)
  obtain ⟨z,⟨e,_⟩,_⟩ := local_output_at_marked_prime (p:=q) (j:=j) ip rp dv
  change z^r=(A:ℤ_[q])^i+(B:ℤ_[q])^j at e
  have a1 : 1≤A^i := pow_pos (by omega : 0<A) _
  have b1 : 1≤B^j := pow_pos (by omega : 0<B) _
  refine ⟨z,?_,?_,e.symm⟩
  · intro h; rw [h,zero_pow rp.ne'] at e
    have : (0:ℕ)=A^i+B^j := by exact_mod_cast e
    omega
  · intro h; rw [h,one_pow] at e
    have : (1:ℕ)=A^i+B^j := by exact_mod_cast e
    omega

end BealLayers.PadicMotion

namespace BealLayers.PadicMotion
open Filter
open scoped Topology
variable {p:ℕ} [Fact p.Prime]

theorem local_output_at_unit  {A b i j r:ℕ} (ip:0 < i) (rp:0 < r)
    (pnext:¬p∣b) (mult:p*r^2∣A) :
    ∃! z:ℤ_[p], z^r=(A:ℤ_[p])^i+((b^r:ℕ):ℤ_[p])^j ∧
      ‖z-(b:ℤ_[p])^j‖ < ‖(r:ℤ_[p])‖ := by
  have next : ‖(b:ℤ_[p])‖=1 := PadicInt.norm_natCast_eq_one_iff.mpr
    ((Fact.out (p:=p.Prime)).coprime_iff_not_dvd.mpr pnext)
  have rn : 0<‖(r:ℤ_[p])‖^2 := pow_pos (norm_pos_iff.mpr (by exact_mod_cast rp.ne')) _
  obtain ⟨k,hk⟩:=mult
  have bound : ‖(A:ℤ_[p])‖ < ‖(r:ℤ_[p])‖^2 := calc
    _ = ‖(p:ℤ_[p])‖*‖(r:ℤ_[p])‖^2*‖(k:ℤ_[p])‖ := by rw [hk]; push_cast; simp [norm_mul]
    _ ≤ ‖(p:ℤ_[p])‖*‖(r:ℤ_[p])‖^2*1 := by gcongr; apply PadicInt.norm_le_one
    _ < _ := by
      rw [mul_one]
      exact mul_lt_of_lt_one_left rn (PadicInt.norm_natCast_lt_one_iff.mpr dvd_rfl)
  have powbd : ‖(A:ℤ_[p])^i‖ < ‖(r:ℤ_[p])‖^2 := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (PadicInt.norm_le_one _) ip.ne').trans_lt bound
  let v:=(b:ℤ_[p])^j
  let T:=(A:ℤ_[p])^i+((b^r:ℕ):ℤ_[p])^j
  have der : ‖(r:ℤ_[p])*v^(r-1)‖=‖(r:ℤ_[p])‖ := by simp only [v,norm_mul,norm_pow,next,one_pow,mul_one]
  have close : ‖v^r-T‖ < ‖(r:ℤ_[p])*v^(r-1)‖^2 := by
    rw [der]
    have eq : v^r-T= -(A:ℤ_[p])^i := by dsimp [v,T]; push_cast; rw [←pow_mul,←pow_mul,mul_comm j r]; ring
    rwa [eq,norm_neg]
  simpa only [der,v,T] using lift_power_layer v T r close


/-- A sequence of primitive integer input pairs converges to a prescribed
power ratio while admitting actual output roots at each prescribed prime. -/
theorem locally_liftable_ray_limits (S:Finset ℕ) {i j r a b:ℕ} (ip:0 < i) (jp:0 < j) (rp:0 < r)
    (ap:0<a) (bp:0<b) (primes:∀q∈S,q.Prime) :
    ∃ A B:ℕ→ℕ, (∀n,0<A n ∧ 0<B n ∧ (A n).Coprime (B n) ∧
      ∀q∈S,∀ _hq:Fact q.Prime,∃z:ℤ_[q],(A n:ℤ_[q])^i+(B n:ℤ_[q])^j=z^r) ∧
      Tendsto (fun n => (A n:ℝ)^i/(B n:ℝ)^j) atTop (𝓝 (((a:ℝ)/b)^(i*(r*j)))) := by
  let M:=(∏q∈S,q)*r^2*a
  let k (n:ℕ):=M*(n+1)
  let A (n:ℕ):=(a*k n)^(r*j)
  let v (n:ℕ):=(b*k n)^i+1
  let B (n:ℕ):=(v n)^r
  have mpos:0<M := Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun q h => (primes q h).pos) (pow_pos rp _)) ap
  have kp (n:ℕ):0<k n := Nat.mul_pos mpos (by omega)
  have rj:0<r*j := Nat.mul_pos rp jp
  refine ⟨A,B,?_,?_⟩
  · intro n
    have cop:(a*k n).Coprime (v n) := by
      by_contra e
      obtain ⟨q,qq,qa,qv⟩:=Nat.Prime.not_coprime_iff_dvd.mp e
      have ak:a∣k n := (dvd_mul_left a _).trans (dvd_mul_right M (n+1))
      have qk:q∣k n := (qq.dvd_mul.mp qa).elim (fun h=>h.trans ak) id
      exact qq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow (dvd_mul_of_dvd_right qk b) ip.ne')).mpr qv)
    refine ⟨pow_pos (Nat.mul_pos ap (kp n)) _,pow_pos (Nat.succ_pos _) _,(cop.pow_left (r*j)).pow_right r,?_⟩
    intro q qs fact
    letI:Fact q.Prime:=fact
    have qM : q*r^2∣M := (mul_dvd_mul (Finset.dvd_prod_of_mem (fun m:ℕ=>m) qs) (dvd_refl (r^2))).trans (dvd_mul_right ..)
    have qK : q*r^2∣k n := qM.trans (dvd_mul_right ..)
    have qA:q*r^2∣A n := (dvd_mul_of_dvd_right qK a).trans (dvd_pow_self _ rj.ne')
    have qv:¬q∣v n := by
      intro d
      exact (primes q qs).not_dvd_one ((Nat.dvd_add_iff_right
        (dvd_pow (dvd_mul_of_dvd_right ((dvd_mul_right ..).trans qK) b) ip.ne')).mpr d)
    obtain ⟨z,⟨e,_⟩,_⟩:=local_output_at_unit (p:=q) (j:=j) ip rp qv qA
    exact ⟨z,e.symm⟩
  · have ka:Tendsto (fun n:ℕ=>(k n:ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      apply tendsto_atTop_mono (fun n => ?_) tendsto_id
      change n≤M*(n+1)
      have e:=Nat.mul_le_mul_right (n+1) mpos; omega
    have decay:Tendsto (fun n:ℕ=>((k n:ℝ))⁻¹^i) atTop (𝓝 0) := by
      simpa [ip.ne'] using (tendsto_inv_atTop_zero.comp ka).pow i
    have nz:(b:ℝ)^i≠0:=pow_ne_zero _ (by exact_mod_cast bp.ne')
    have bound:=((tendsto_const_nhds (x:=(a:ℝ)^i)).div
      ((tendsto_const_nhds (x:=(b:ℝ)^i)).add decay) (by simpa using nz)).pow (r*j)
    rw [show ((a:ℝ)/b)^(i*(r*j))=(((a:ℝ)^i)/((b:ℝ)^i+0))^(r*j) by rw [pow_mul,div_pow,add_zero]]
    apply bound.congr
    intro n
    have kn:(k n:ℝ)≠0:=by exact_mod_cast (kp n).ne'
    dsimp only [A,B,v]
    push_cast
    change ((a:ℝ)^i/((b:ℝ)^i+((k n:ℝ))⁻¹^i))^(r*j) =
      (((a:ℝ)*k n)^(r*j))^i / ((((b:ℝ)*k n)^i+1)^r)^j
    have ratio : (a:ℝ)^i/((b:ℝ)^i+((k n:ℝ))⁻¹^i) =
        ((a:ℝ)*k n)^i/(((b:ℝ)*k n)^i+1) := by
      rw [mul_pow,mul_pow,inv_pow]
      have kpos:0<(k n:ℝ)^i := pow_pos (by exact_mod_cast kp n) _
      have bpos:0<(b:ℝ)^i := pow_pos (by exact_mod_cast bp) _
      field_simp
    rw [ratio,div_pow,←pow_mul,←pow_mul,←pow_mul]
    rw [show i*(r*j)=r*j*i by ring]

end BealLayers.PadicMotion

namespace BealLayers.PadicMotion
open Filter
open scoped Topology

/-- Every open real interval of positive power ratios contains a primitive
integer input pair with an actual output root in each prescribed local field. -/
theorem finite_local_sets_dense (S:Finset ℕ) {i j r:ℕ} (ip:0 < i) (jp:0 < j) (rp:0 < r)
    (primes:∀q∈S,q.Prime) {u v:ℝ} (up:0<u) (uv:u<v) :
    ∃ A B:ℕ, 0<A ∧ 0<B ∧ A.Coprime B ∧ u<(A:ℝ)^i/(B:ℝ)^j ∧ (A:ℝ)^i/(B:ℝ)^j<v ∧
      ∀q∈S,∀ _hq:Fact q.Prime,∃z:ℤ_[q],(A:ℤ_[q])^i+(B:ℤ_[q])^j=z^r := by
  let e:=i*(r*j)
  have ep:0<e:=Nat.mul_pos ip (Nat.mul_pos rp jp)
  have inv:0<(e:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast ep)
  have vp:=up.trans uv
  obtain ⟨q,lo,hi⟩:=exists_rat_btwn (Real.rpow_lt_rpow up.le uv inv)
  have qp : 0<(q:ℝ) := (Real.rpow_pos_of_pos up _).trans lo
  have qq : 0<q := by exact_mod_cast qp
  have np:0<q.num := Rat.num_pos.mpr qq
  have qrep : (q.num.natAbs:ℝ)/q.den=q := by
    rw [Rat.cast_def]
    congr 1
    generalize hz:q.num=k at np ⊢
    cases k <;> simp_all
  obtain ⟨A,B,places,limit⟩:=locally_liftable_ray_limits S ip jp rp (Int.natAbs_pos.mpr np.ne') q.den_pos primes
  rw [qrep] at limit
  have l:u<(q:ℝ)^e := by
    rw [←Real.rpow_inv_natCast_pow up.le ep.ne']
    exact pow_lt_pow_left₀ lo (Real.rpow_nonneg up.le _) ep.ne'
  have h:(q:ℝ)^e<v := by
    rw [←Real.rpow_inv_natCast_pow vp.le ep.ne']
    exact pow_lt_pow_left₀ hi qp.le ep.ne'
  have eventual : ∀ᶠ n in atTop, (A n:ℝ)^i/(B n:ℝ)^j∈Set.Ioo u v := limit (Ioo_mem_nhds l h)
  obtain ⟨n,hn⟩:=eventual.exists
  obtain ⟨pa,pb,co,roots⟩:=places n
  exact ⟨A n,B n,pa,pb,co,hn.1,hn.2,roots⟩

end BealLayers.PadicMotion

namespace BealLayers.PadicMotion
open Filter
open scoped Topology

private theorem shifted_coprime {a b u k : ℕ} (large : a ≤ b*u) (det : b*u-a ∣ k) :
    (a*k+u).Coprime (b*k+1) := by
  by_contra h
  obtain ⟨p, pp, hx, hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have e : b*(a*k+u) = a*(b*k+1)+(b*u-a) := by
    have t := Nat.sub_add_cancel large
    calc
      _ = a*(b*k)+b*u := by ring
      _ = _ := by rw [mul_add,mul_one]; omega
  have hd := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hy a)).mpr
    (e ▸ dvd_mul_of_dvd_right hx b)
  exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (hd.trans det) b)).mpr hy)

private theorem adjacent_power_gap {x r : ℕ} (hx : 0 < x) (hr : 2≤r) :
    ¬∃ c : ℕ, x^r+1=c^r := by
  rintro ⟨c,e⟩
  have xc : x<c := by
    by_contra! bad
    have h := Nat.pow_le_pow_left bad r
    omega
  have lower := Nat.pow_le_pow_left (show x+1≤c by omega) r
  obtain ⟨k,hk⟩ : ∃k, r=k+2 := ⟨r-2,by omega⟩
  rw [hk,pow_add,pow_add] at e
  rw [hk,pow_add,pow_add] at lower
  have d:= Nat.pow_le_pow_left (show x≤x+1 by omega) k
  have v:=Nat.mul_le_mul_right ((x+1)^2) d
  have xp : 0 < x^k:=pow_pos hx _
  nlinarith only [e,lower,v,xp,hx,Nat.mul_pos xp hx]

/-- Primitive rays with a prescribed finite residue class and actual roots at
every prime in S approximate any positive rational slope raised to i*r*j. -/
theorem primitive_residue_ray_limits (S : Finset ℕ) {i j r a b M m : ℕ}
    (ip: 0 < i) (jp: 0 < j) (rp: 0 < r) (ap: 0 < a) (bp: 0 < b) (mp: 0 < m) (MP: 0 < M)
    (primes:∀q∈S,q.Prime) (marked:∀q∈S,q*r^2 ∣ M) :
    ∃ A B : ℕ → ℕ, (∀n, 0<A n ∧ 0<B n ∧ (A n).Coprime (B n) ∧
        A n^i + B n^j ≡ M^(i*(r*j))+1 [MOD m] ∧
        ∀p∈S, ∀ _hp:Fact p.Prime, ∃z:ℤ_[p], (A n:ℤ_[p])^i+(B n:ℤ_[p])^j=z^r) ∧
      Tendsto (fun n => (A n:ℝ)^i/(B n:ℝ)^j) atTop (𝓝 (((a:ℝ)/b)^(i*(r*j)))) := by
  let u := M + m*M*(a+1)
  have um : M ∣ u := dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (dvd_mul_left M m) _)
  have big : a < b*u := by
    have mm : 0 < m*M := Nat.mul_pos mp MP
    have q:=Nat.mul_le_mul_right (a+1) mm
    have t:=Nat.mul_le_mul_right u bp
    dsimp [u] at *; omega
  let D := m*M*(b*u-a)
  have dp : 0 < D := Nat.mul_pos (Nat.mul_pos mp MP) (Nat.sub_pos_of_lt big)
  let k (n:ℕ) := D*(n+1)
  let X (n:ℕ) := a*k n + u
  let Y (n:ℕ) := b*k n + 1
  let A (n:ℕ) := X n^(r*j)
  let B (n:ℕ) := Y n^(r*i)
  have kp (n:ℕ) : 0 < k n := Nat.mul_pos dp (Nat.succ_pos _)
  have dM : M ∣ D := (dvd_mul_left M m).trans (dvd_mul_right ..)
  have dm : m ∣ D := (dvd_mul_right m M).trans (dvd_mul_right ..)
  have up : 0 < u := by dsimp [u];omega
  refine ⟨A,B,?_,?_⟩
  · intro n
    have mk : m ∣ k n := dm.trans (dvd_mul_right ..)
    have Mk : M ∣ k n := dM.trans (dvd_mul_right ..)
    have k0 : k n ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr mk
    have u0 : m*M*(a+1) ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_right m M).trans (dvd_mul_right ..))
    have xu : X n ≡ M [MOD m] := by
      simpa [X,u] using ((Nat.ModEq.refl a).mul k0).add ((Nat.ModEq.refl M).add u0)
    have y1 : Y n ≡ 1 [MOD m] := by
      simpa [Y] using ((Nat.ModEq.refl b).mul k0).add (Nat.ModEq.refl 1)
    have cp := shifted_coprime big.le ((dvd_mul_left (b*u-a) (m*M)).trans (dvd_mul_right D (n+1)))
    refine ⟨pow_pos (Nat.add_pos_right _ up) _,pow_pos (Nat.succ_pos _) _,
      (cp.pow_left (r*j)).pow_right (r*i),?_,?_⟩
    · simpa only [A,B,←pow_mul,show r*j*i=i*(r*j) by ring,one_pow] using
        ((xu.pow (r*j)).pow i).add ((y1.pow (r*i)).pow j)
    · intro p hs fact
      let : Fact p.Prime := fact
      have px : p*r^2 ∣ X n := (marked p hs).trans (dvd_add (dvd_mul_of_dvd_right Mk a) um)
      have py : ¬p∣Y n := by
        intro h
        have pk : p∣k n := ((dvd_mul_right p (r^2)).trans (marked p hs)).trans Mk
        exact (primes p hs).not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right pk b)).mpr h)
      obtain ⟨z, h, _⟩ := local_output_at_unit (p:=p) (j:=j) ip rp
        (b:=Y n^i) (fun pe=>py ((primes p hs).dvd_of_dvd_pow pe))
        (px.trans (dvd_pow_self _ (Nat.mul_pos rp jp).ne'))
      exact ⟨z,by simpa only [A,B,←pow_mul, mul_comm i r] using h.1.symm⟩
  · have ka : Tendsto (fun n:ℕ => (k n:ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      apply tendsto_atTop_mono (fun n => ?_) tendsto_id
      change n ≤ D*(n+1)
      have e:=Nat.mul_le_mul_right (n+1) dp; omega
    have decay := tendsto_inv_atTop_zero.comp ka
    have num := tendsto_const_nhds (x:=(a:ℝ)) |>.add (decay.const_mul (u:ℝ))
    have den := tendsto_const_nhds (x:=(b:ℝ)) |>.add decay
    have nz : (b:ℝ)+0≠0 := by simpa using (show (b:ℝ)≠0 by exact_mod_cast bp.ne')
    have limit := (num.div den nz).pow (i*(r*j))
    simp only [mul_zero,add_zero] at limit
    apply limit.congr
    intro n
    have kn : (k n:ℝ)≠0 := by exact_mod_cast (kp n).ne'
    have ratio : ((a:ℝ)+(u:ℝ)*(k n:ℝ)⁻¹)/((b:ℝ)+(k n:ℝ)⁻¹) =
        ((a:ℝ)*k n+u)/((b:ℝ)*k n+1) := by field_simp
    change (((a:ℝ)+(u:ℝ)*(k n:ℝ)⁻¹)/((b:ℝ)+(k n:ℝ)⁻¹))^_ = _
    dsimp only [A,B,X,Y]
    push_cast
    rw [ratio, div_pow,←pow_mul,←pow_mul]
    ring_nf

/-- For each fixed finite list of local tests there is a *single* further
prime and a *single* precision excluding outputs on a dense set of primitive
rays which pass all the prescribed tests. Both are fixed before the interval. -/
theorem dense_rays_with_fixed_missing_prime (S : Finset ℕ) {i j r : ℕ}
    (ip : 0 < i) (jp : 0 < j) (hr : 2 ≤ r) (primes : ∀q∈S,q.Prime) :
    ∃ p k : ℕ, p.Prime ∧ p ∉ S ∧ 0 < k ∧ ∀ {u v : ℝ}, 0 < u → u < v →
      ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A.Coprime B ∧ u < (A:ℝ)^i/(B:ℝ)^j ∧ (A:ℝ)^i/(B:ℝ)^j < v ∧
        (∀ q∈S, ∀ _hq:Fact q.Prime, ∃ z:ℤ_[q], (A:ℤ_[q])^i+(B:ℤ_[q])^j=z^r) ∧
        p ∣ A^i+B^j ∧ (∀ x : ℕ, ¬x^r ≡ A^i+B^j [MOD p^k]) ∧
        (∀ _hp:Fact p.Prime, ¬∃ z:ℤ_[p], (A:ℤ_[p])^i+(B:ℤ_[p])^j=z^r) ∧
        ¬∃ c : ℕ, A^i+B^j=c^r := by
  let M := (∏ q∈S,q)*r^2
  let e := i*(r*j)
  let N := M^e+1
  have rp : 0<r := by omega
  have MP : 0<M := Nat.mul_pos (Finset.prod_pos (fun q h => (primes q h).pos)) (pow_pos rp _)
  have ep : 0<e := Nat.mul_pos ip (Nat.mul_pos rp jp)
  have marked (q) (h : q∈S) : q*r^2 ∣ M :=
    mul_dvd_mul (Finset.dvd_prod_of_mem id h) (dvd_refl _)
  have notpow : ¬∃ c : ℕ, N = c^r := by
    have en : e = (i*j)*r := by dsimp [e]; ring
    dsimp only [N]
    rw [en,pow_mul]
    exact adjacent_power_gap (pow_pos MP _) hr
  obtain ⟨p,ps,_,bad⟩ := BealLayers.LocalGlobal.nonpower_has_precision_witness (N:=N) (r:=r)
    (Nat.succ_pos _) notpow
  let k:=N.factorization p+1
  have pp:=Nat.prime_of_mem_primeFactors ps
  have pd:=Nat.dvd_of_mem_primeFactors ps
  have out : p∉S := by
    intro inside
    have pm : p∣M := (dvd_mul_right p (r^2)).trans (marked p inside)
    exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow pm ep.ne')).mpr pd)
  refine ⟨p,k,pp,out,Nat.succ_pos _,?_⟩
  intro u v up uv
  have inv:0<(e:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast ep)
  have vp:=up.trans uv
  obtain ⟨q,lo,hi⟩:=exists_rat_btwn (Real.rpow_lt_rpow up.le uv inv)
  have qp : 0<(q:ℝ) := (Real.rpow_pos_of_pos up _).trans lo
  have qq : 0<q := by exact_mod_cast qp
  have np:0<q.num := Rat.num_pos.mpr qq
  have qrep : (q.num.natAbs:ℝ)/q.den=q := by
    rw [Rat.cast_def]
    congr 1
    generalize hz:q.num=z at np ⊢
    cases z <;> simp_all
  obtain ⟨A,B,places,limit⟩ := primitive_residue_ray_limits S ip jp rp (Int.natAbs_pos.mpr np.ne')
    q.den_pos (pow_pos pp.pos k) MP primes marked
  rw [qrep] at limit
  have l:u<(q:ℝ)^e := by
    rw [←Real.rpow_inv_natCast_pow up.le ep.ne']
    exact pow_lt_pow_left₀ lo (Real.rpow_nonneg up.le _) ep.ne'
  have h:(q:ℝ)^e<v := by
    rw [←Real.rpow_inv_natCast_pow vp.le ep.ne']
    exact pow_lt_pow_left₀ hi qp.le ep.ne'
  have ev : ∀ᶠ n in atTop, (A n:ℝ)^i/(B n:ℝ)^j∈Set.Ioo u v := limit (Ioo_mem_nhds l h)
  obtain ⟨n,hn⟩:=ev.exists
  obtain ⟨pa,pb,co,eq,places⟩:=places n
  have nores (x : ℕ) (hx : x^r ≡ A n^i+B n^j [MOD p^k]) : False := bad x (hx.trans eq)
  refine ⟨A n,B n,pa,pb,co,hn.1,hn.2,places,(eq.dvd_iff (dvd_pow_self _ (Nat.succ_ne_zero _))).mpr pd,
    nores,?_,?_⟩
  · intro fact
    let : Fact p.Prime := fact
    rintro ⟨z,hz⟩
    let w := PadicInt.toZModPow k z
    apply nores w.val
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have zz:=congrArg (PadicInt.toZModPow k) hz
    simpa only [Nat.cast_pow,Nat.cast_add,ZMod.natCast_zmod_val,map_add,map_pow,map_natCast,w] using zz.symm
  · rintro ⟨c,hc⟩
    exact nores c (hc ▸ Nat.ModEq.refl _)

end BealLayers.PadicMotion

/-! A single bounded residue represents the three power marks on a primitive
additive ray. Its reductions specify separate roots at the three coordinates. -/

namespace BealLayers.LocalGlobal

private theorem ring_mark_iff_nat {N k : ℕ} (hN : 0 < N) :
    (∃ z : ZMod (N^2), (N : ZMod (N^2)) = z^k) ↔
    ∃ a : ℕ, a^k ≡ N [MOD N^2] := by
  letI : NeZero (N^2) := ⟨pow_ne_zero _ hN.ne'⟩
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using hz.symm)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by simpa only [Nat.cast_pow] using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr ha).symm⟩

/-- On a primitive additive ray a joint exponent mark is equivalent to one
residue below the product of the coordinate moduli, with the indicated powers
in its three different reductions. -/
theorem joint_ray_residue {X Y Z i j r : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (co : X.Coprime Y) (sum : X + Y = Z) :
    ((∃ x : ZMod (X^2), (X : ZMod (X^2)) = x^i) ∧
     (∃ y : ZMod (Y^2), (Y : ZMod (Y^2)) = y^j) ∧
     (∃ z : ZMod (Z^2), (Z : ZMod (Z^2)) = z^r)) ↔
    ∃ t : ℕ, t < (X*Y*Z)^2 ∧ t^i ≡ X [MOD X^2] ∧
       t^j ≡ Y [MOD Y^2] ∧ t^r ≡ Z [MOD Z^2] := by
  have hz : 0 < Z := sum ▸ add_pos hx hy
  rw [ring_mark_iff_nat hx, ring_mark_iff_nat hy, ring_mark_iff_nat hz]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    have cxz : X.Coprime Z := by simpa [←sum] using co
    have cyz : Y.Coprime Z := by simpa [←sum, add_comm X Y] using co.symm
    have copxy : (X^2).Coprime (Y^2) := (co.pow_left _).pow_right _
    have cop : (X^2*Y^2).Coprime (Z^2) :=
      ((cxz.pow_left _).pow_right _).mul_left ((cyz.pow_left _).pow_right _)
    let u := Nat.chineseRemainder copxy a b
    let t := Nat.chineseRemainder cop u.val c
    have htx : t.val ≡ u.val [MOD X^2] := t.prop.1.of_dvd (dvd_mul_right _ _)
    have hty : t.val ≡ u.val [MOD Y^2] := t.prop.1.of_dvd (dvd_mul_left _ _)
    have lt : t.val < (X^2*Y^2)*Z^2 := Nat.chineseRemainder_lt_mul cop _ _
      (mul_ne_zero (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne')) (pow_ne_zero _ hz.ne')
    exact ⟨t, by simpa only [mul_pow] using lt,
      ((htx.trans u.prop.1).pow _).trans ha, ((hty.trans u.prop.2).pow _).trans hb,
      (t.prop.2.pow _).trans hc⟩
  · rintro ⟨t, _, htx, hty, htz⟩
    exact ⟨⟨t,htx⟩, ⟨t,hty⟩, ⟨t,htz⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- Any representative of a root modulo N times a multiple of its radical
recovers the actual natural root by one gcd. -/
theorem gcd_recovers_support_root {N m r t : ℕ} (hN : 0 < N)
    (support : ∀ p ∈ N.primeFactors, p ∣ m) (cong : t^r ≡ N [MOD N*m]) :
    (t.gcd N)^r = N := by
  obtain ⟨u, hu⟩ : N ∣ t^r := (cong.dvd_iff (dvd_mul_right N m)).mpr dvd_rfl
  have uu : u ≡ 1 [MOD m] := Nat.ModEq.mul_left_cancel' hN.ne'
    (by simpa only [mul_one, ←hu] using cong)
  have co : N.Coprime u := Nat.coprime_of_dvd' fun p hp pn pu =>
    (uu.dvd_iff (support p (Nat.mem_primeFactors.mpr ⟨hp,pn,hN.ne'⟩))).mp pu
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) hu.symm
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.symm.gcd_eq_one)
    ((Nat.mul_comm u N).trans hu.symm)
  cases r with
  | zero => simpa only [pow_zero] using ha.symm
  | succ k =>
    have product : t = a*b := (Nat.pow_left_inj (Nat.succ_ne_zero k)).mp
      (by rw [hu, ha, hb, mul_pow])
    rw [ha,hb,Nat.coprime_pow_left_iff (Nat.succ_pos _),Nat.coprime_pow_right_iff (Nat.succ_pos _)] at co
    have small : (a*b).gcd (a^(k+1)) = a := by
      rw [pow_succ', Nat.gcd_mul_left, (co.symm.pow_right k).gcd_eq_one, Nat.mul_one]
    rw [product,ha,small]

theorem gcd_recovers_square_root {N r t : ℕ} (hN : 0 < N) (cong : t^r ≡ N [MOD N^2]) :
    (t.gcd N)^r = N :=
  gcd_recovers_support_root hN (fun _ hp => Nat.dvd_of_mem_primeFactors hp)
    (by simpa only [pow_two] using cong)

/-- One representative determines all three integer power roots of a marked
ray. The three recovery computations take gcds with different coordinates. -/
theorem gcd_recovers_joint_ray {X Y Z i j r t : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (sum : X+Y=Z) (tx : t^i ≡ X [MOD X^2]) (ty : t^j ≡ Y [MOD Y^2])
    (tz : t^r ≡ Z [MOD Z^2]) :
    (t.gcd X)^i = X ∧ (t.gcd Y)^j = Y ∧ (t.gcd Z)^r = Z :=
  ⟨gcd_recovers_square_root hx tx, gcd_recovers_square_root hy ty,
    gcd_recovers_square_root (sum ▸ add_pos hx hy) tz⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- The full Beal conjecture is equivalent to a single bad output
multiplicity on each primitive positive input. -/
theorem beal_iff_primitive_prime_obstruction :
    BealConjecture.bealConjecture ↔
      ∀ A B i j r : ℕ, 0 < A → 0 < B → A.Coprime B →
        3 ≤ i → 3 ≤ j → 3 ≤ r →
        ∃ p ∈ (A^i+B^j).primeFactors, ¬r ∣ (A^i+B^j).factorization p := by
  classical
  constructor
  · intro beal A B i j r ap bp cop hi hj hr
    by_contra! allgood
    have pos : 0 < A^i+B^j := by positivity
    obtain ⟨C,eq⟩ := (power_iff_factorization (r:=r) pos).2 allgood
    have cn : C ≠ 0 := by
      rintro rfl
      rw [eq,zero_pow (by omega : r≠0)] at pos
      omega
    have g := beal ap.ne' bp.ne' cn hi hj hr eq
    have da : Finset.gcd {A,B,C} id ∣ A := Finset.gcd_dvd (Finset.mem_insert_self A _)
    have db : Finset.gcd {A,B,C} id ∣ B := Finset.gcd_dvd (by simp)
    rw [Nat.eq_one_of_dvd_coprimes cop da db] at g
    exact (lt_irrefl _ g)
  · intro obstruct A B C i j r an bn cn hi hj hr eq
    by_cases co : A.Coprime B
    · obtain ⟨p, hp, bad⟩ := obstruct A B i j r (Nat.pos_of_ne_zero an) (Nat.pos_of_ne_zero bn) co hi hj hr
      have pos : 0 < A^i+B^j := add_pos (pow_pos (Nat.pos_of_ne_zero an) _) (pow_pos (Nat.pos_of_ne_zero bn) _)
      exact (bad ((power_iff_factorization (r := r) pos).1 ⟨C,eq⟩ p hp)).elim
    · obtain ⟨p, pp, pa, pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp co
      have pc : p ∣ C := pp.dvd_of_dvd_pow (eq ▸ dvd_add
        (dvd_pow pa (by omega : i≠0)) (dvd_pow pb (by omega : j≠0)))
      have pg : p ∣ Finset.gcd {A,B,C} id := by
        apply Finset.dvd_gcd
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      have ga : Finset.gcd {A,B,C} id ∣ A := Finset.gcd_dvd (Finset.mem_insert_self A _)
      have gn : Finset.gcd {A,B,C} id ≠ 0 := by
        intro g
        exact an (zero_dvd_iff.mp (g ▸ ga))
      exact pp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero gn) pg)

end BealLayers.LocalGlobal

/-! Linear factors of sums of powers with an odd common input index. -/

namespace BealLayers.LocalGlobal

private theorem odd_dyadic_lte {U V d : ℕ} (up : 0 < U) (od : Odd d)
    (sd : 2 ∣ U+V) (nu : ¬ 2 ∣ U) :
    padicValNat 2 (U^d+V^d) = padicValNat 2 (U+V) := by
  have sz : (2:ℤ) ∣ (U:ℤ)-(-(V:ℤ)) := by simpa using (Int.natCast_dvd_natCast.mpr sd)
  have uz : ¬(2:ℤ) ∣ (U:ℤ) := by exact_mod_cast nu
  have dz : ¬(2:ℤ) ∣ (d:ℤ) := by exact_mod_cast od.not_two_dvd_nat
  have e := emultiplicity_pow_sub_pow_of_prime Int.prime_two sz uz dz
  rw [od.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at e
  rw [← Nat.cast_inj (R := ℕ∞), padicValNat_eq_emultiplicity (show U^d+V^d≠0 by positivity),
    padicValNat_eq_emultiplicity (show U+V≠0 by positivity)]
  rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity (a:=2) (b:=U+V)]
  exact_mod_cast e

/-- Exact output order at all primes of the linear factor, including 2. -/
theorem odd_linear_multiplicity {U V d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (hp : p.Prime) (ps : p ∣ U+V) :
    (U^d+V^d).factorization p = (U+V).factorization p + d.factorization p := by
  have nu : ¬ p ∣ U := fun pu => hp.not_dvd_one <|
    co.gcd_eq_one ▸ Nat.dvd_gcd pu ((Nat.dvd_add_right pu).mp ps)
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  rcases eq_or_ne p 2 with rfl | pn
  · rw [padicValNat.eq_zero_of_not_dvd od.not_two_dvd_nat, add_zero]
    exact odd_dyadic_lte up od ps nu
  · exact padicValNat.pow_add_pow (hp.odd_of_ne_two pn) ps nu od

/-- The part of a number on a specified finite set of primes. -/
def primePart (S : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

theorem primePart_dvd (S : Finset ℕ) {n : ℕ} (hn : 0 < n) : primePart S n ∣ n := by
  have eq : primePart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
    unfold primePart
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p ps pn
    have no : p ∉ n.primeFactors := fun z => pn (Finset.mem_inter.mpr ⟨ps,z⟩)
    have zer : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using no)
    simp [zer]
  rw [eq]
  calc
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors _ Finset.inter_subset_right
    _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm

/-- Multiplication by exactly the part of d supported on U+V turns the
linear factor into an rth power. The recovered root divides the original C. -/
theorem odd_linear_twisted_power {U V d C r : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (eq : U^d+V^d=C^r) :
    (U+V) * primePart (U+V).primeFactors d = (primePart (U+V).primeFactors C)^r ∧
    primePart (U+V).primeFactors d ∣ d ∧ primePart (U+V).primeFactors C ∣ C := by
  refine ⟨?_, primePart_dvd _ od.pos, primePart_dvd _ cp⟩
  let S := (U+V).primeFactors
  have linear : U+V = ∏ p ∈ S, p ^ (U+V).factorization p :=
    Nat.prod_primeFactors_pow_factorization (by positivity)
  calc
    _ = (∏ p ∈ S, p ^ (U+V).factorization p) * (∏ p ∈ S, p ^ d.factorization p) :=
      congrArg (· * primePart S d) linear
    _ = ∏ p ∈ S, (p ^ C.factorization p)^r := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p ps
      have e := odd_linear_multiplicity up co od (Nat.prime_of_mem_primeFactors ps) (Nat.dvd_of_mem_primeFactors ps)
      rw [eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at e
      rw [← pow_add, ← pow_mul, ← e, mul_comm r]
    _ = _ := Finset.prod_pow ..

theorem mixed_odd_linear_twist {A B i j d C r : ℕ} (ap : 0 < A) (co : A.Coprime B)
    (di : d ∣ i) (dj : d ∣ j) (od : Odd d) (cp : 0 < C) (eq : A^i+B^j = C^r) :
    let L := A^(i/d)+B^(j/d)
    L * primePart L.primeFactors d = (primePart L.primeFactors C)^r ∧
    primePart L.primeFactors d ∣ d ∧ primePart L.primeFactors C ∣ C := by
  exact odd_linear_twisted_power (pow_pos ap _) ((co.pow_left _).pow_right _) od cp
    (by rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel di, Nat.div_mul_cancel dj])

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

theorem linear_order_bound {U V C r d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (hp : p.Prime) (pl : p ∣ U+V) (eq : U^d+V^d=C^r) :
    r ∣ (U+V).factorization p + d.factorization p ∧
    r ≤ (U+V).factorization p + d.factorization p := by
  have e := odd_linear_multiplicity up co od hp pl
  rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at e
  have div : r ∣ (U+V).factorization p + d.factorization p := ⟨_, e.symm⟩
  exact ⟨div,Nat.le_of_dvd (Nat.add_pos_left (hp.factorization_pos_of_dvd (by positivity) pl) _) div⟩

/-- The rth power of the squarefree kernel of the linear factor divides the
linear factor times the common odd index. -/
theorem linear_radical_power_dvd {U V C r d : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (eq : U^d+V^d=C^r) :
    (∏ p ∈ (U+V).primeFactors, p)^r ∣ (U+V)*d := by
  obtain ⟨tw,ed,_⟩ := odd_linear_twisted_power up co od cp eq
  have incl : (∏ p ∈ (U+V).primeFactors,p) ∣ primePart (U+V).primeFactors C := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p pp
    have prime := Nat.prime_of_mem_primeFactors pp
    have pl := Nat.dvd_of_mem_primeFactors pp
    have pc : p ∣ C := prime.dvd_of_dvd_pow (eq ▸ pl.trans (od.nat_add_dvd_pow_add_pow U V))
    exact dvd_pow_self _ (prime.factorization_pos_of_dvd cp.ne' pc).ne'
  have stretch := pow_dvd_pow_of_dvd incl r
  rw [← tw] at stretch
  exact stretch.trans (Nat.mul_dvd_mul_left _ ed)

theorem squarefree_linear_power_dvd_index {U V C r d : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (rp : 0 < r) (eq : U^d+V^d=C^r)
    (sf : Squarefree (U+V)) : (U+V)^(r-1) ∣ d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
  have h := linear_radical_power_dvd up co od cp eq
  rw [Nat.prod_primeFactors_of_squarefree sf, pow_succ'] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<U+V) h

theorem squarefree_index_forces_repeated_linear_prime {U V C r d : ℕ} (up : 0 < U)
    (vp : 0 < V) (co : U.Coprime V) (od : Odd d) (ds : Squarefree d) (rg : 3 ≤ r)
    (eq : U^d+V^d=C^r) : ¬Squarefree (U+V) := by
  intro sf
  obtain ⟨p,hp,pl⟩ := Nat.exists_prime_and_dvd (show U+V≠1 by omega)
  have b := (linear_order_bound up co od hp pl eq).2
  rw [Nat.factorization_eq_one_of_squarefree sf hp pl] at b
  have lim := ds.natFactorization_le_one p
  omega

/-- Applies to a mixed signature as soon as the two input exponents have any
odd squarefree common divisor. -/
theorem mixed_squarefree_linear_impossible {A B i j C r d : ℕ} (ap : 0 < A) (bp : 0 < B)
    (co : A.Coprime B) (di : d ∣ i) (dj : d ∣ j) (od : Odd d) (ds : Squarefree d)
    (rg : 3 ≤ r) (eq : A^i+B^j=C^r) : ¬Squarefree (A^(i/d)+B^(j/d)) := by
  exact squarefree_index_forces_repeated_linear_prime (pow_pos ap _) (pow_pos bp _)
    ((co.pow_left _).pow_right _) od ds rg
    (by rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel di, Nat.div_mul_cancel dj])

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

theorem squarefree_index_linear_orders {U V C r d : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (ds : Squarefree d) (eq : U^d+V^d=C^r) :
    (∀ p ∈ (U+V).primeFactors, p^(r-1) ∣ U+V ∧ (¬p ∣ d → p^r ∣ U+V)) ∧
    (∏ p ∈ (U+V).primeFactors, p)^(r-1) ∣ U+V := by
  have line (p : ℕ) (hp : p ∈ (U+V).primeFactors) :
      r-1 ≤ (U+V).factorization p ∧ (¬p ∣ d → r ≤ (U+V).factorization p) := by
    have hi := (linear_order_bound up co od (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) eq).2
    have lim := ds.natFactorization_le_one p
    exact ⟨by omega, fun nd => by simpa [Nat.factorization_eq_zero_of_not_dvd nd] using hi⟩
  constructor
  · intro p hp
    have iff (k : ℕ) := (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (k := k) (show U+V≠0 by positivity)
    exact ⟨(iff _).mpr (line p hp).1, fun nd => (iff _).mpr ((line p hp).2 nd)⟩
  · calc
      _ = ∏ p ∈ (U+V).primeFactors, p^(r-1) := (Finset.prod_pow ..).symm
      _ ∣ ∏ p ∈ (U+V).primeFactors, p^(U+V).factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow _ (line p hp).1
      _ = _ := (Nat.prod_primeFactors_pow_factorization (by positivity)).symm

private theorem primePart_inter (S : Finset ℕ) (n : ℕ) :
    primePart S n = ∏ p ∈ n.primeFactors ∩ S, p^n.factorization p := by
  unfold primePart
  symm
  apply Finset.prod_subset Finset.inter_subset_right
  intro p ps pn
  have no : p ∉ n.primeFactors := fun z => pn (Finset.mem_inter.mpr ⟨z,ps⟩)
  have zero : n.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using no)
  simp [zero]

private theorem primePart_squarefree {L d : ℕ} (lp : 0 < L) (ds : Squarefree d) :
    primePart L.primeFactors d = L.gcd d := by
  have gs := ds.squarefree_of_dvd (Nat.gcd_dvd_right L d)
  rw [primePart_inter, ← Nat.prod_primeFactors_of_squarefree gs, Nat.primeFactors_gcd lp.ne' ds.ne_zero,
      Finset.inter_comm L.primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  have pd := (Finset.mem_inter.mp hp).1
  rw [Nat.factorization_eq_one_of_squarefree ds (Nat.prime_of_mem_primeFactors pd) (Nat.dvd_of_mem_primeFactors pd), pow_one]

private theorem primePart_split {L C : ℕ} (lp : 0 < L) (cp : 0 < C) :
    ∃ t : ℕ, C=primePart L.primeFactors C*t ∧ L.Coprime t := by
  let S := C.primeFactors \ L.primeFactors
  refine ⟨∏ p ∈ S, p^C.factorization p,?_,?_⟩
  · rw [primePart_inter,Finset.prod_inter_mul_prod_sdiff]
    exact Nat.prod_primeFactors_pow_factorization cp.ne'
  · apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨pc,pl⟩ := Finset.mem_sdiff.mp hp
    have prime := Nat.prime_of_mem_primeFactors pc
    exact (prime.coprime_iff_not_dvd.mpr (fun dv => pl (prime.mem_primeFactors dv lp.ne'))).symm.pow_right _

/-- The full split at a squarefree odd index. Writing L=U+V and g=gcd(L,d),
the complementary quotient is g times an rth power coprime to L. -/
theorem squarefree_index_exact_split {U V d C r : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (ds : Squarefree d) (cp : 0 < C) (rp : 0 < r) (eq : U^d+V^d=C^r) :
    let L := U+V
    let g := L.gcd d
    ∃ w t : ℕ, L=g^(r-1)*w^r ∧ U^d+V^d=L*(g*t^r) ∧ C=g*w*t ∧ L.Coprime t := by
  let L := U+V
  let g := L.gcd d
  let R := primePart L.primeFactors C
  have lp : 0<L := by dsimp [L]; positivity
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ lp
  have gs : Squarefree g := ds.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have lw : L*g=R^r := by
    simpa only [L,g,R,primePart_squarefree lp ds] using (odd_linear_twisted_power up co od cp eq).1
  obtain ⟨t,ct,sep⟩ := primePart_split lp cp
  have gr : g ∣ R := (gs.dvd_pow_iff_dvd rp.ne').mp (lw ▸ dvd_mul_left _ _)
  obtain ⟨w,hw⟩ := gr
  refine ⟨w,t,?_,?_,?_,sep⟩
  · apply Nat.eq_of_mul_eq_mul_left gp
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
    change g*L=g*(g^n*w^(n+1))
    rw [mul_comm g L, lw, hw, mul_pow, pow_succ' g, mul_assoc]
  · calc
      _ = (R*t)^r := by rw [eq,← ct]
      _ = L*(g*t^r) := by rw [mul_pow,← lw,mul_assoc]
  · change C = g*w*t
    exact ct.trans (congrArg (·*t) hw)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- The r-power-free part, computed by reducing the local valuations modulo r. -/
def powerKernel (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p % r)

theorem kernel_times_candidate {N r : ℕ} (np : 0 < N) :
    N = powerKernel N r * (rootCandidate N r)^r := by
  unfold powerKernel rootCandidate
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ p ∈ N.primeFactors, p^N.factorization p := Nat.prod_primeFactors_pow_factorization np.ne'
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add, mul_comm (N.factorization p/r) r, Nat.mod_add_div]

/-- For every odd common index d, including nonsquarefree indices, the
canonical r-power-free twist is bounded by d^(r-1) in divisibility. -/
theorem odd_linear_kernel_dvd {U V d C r : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (rp : 0 < r) (eq : U^d+V^d=C^r) :
    powerKernel (U+V) r ∣ d^(r-1) := by
  apply Dvd.dvd.trans _ (pow_dvd_pow_of_dvd (primePart_dvd (U+V).primeFactors od.pos) (r-1))
  unfold primePart powerKernel
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p ph
  have pp := Nat.prime_of_mem_primeFactors ph
  have pl := Nat.dvd_of_mem_primeFactors ph
  rw [← pow_mul]
  apply pow_dvd_pow
  by_cases pd : p ∣ d
  · have v := pp.factorization_pos_of_dvd od.pos.ne' pd
    have b := Nat.mod_lt ((U+V).factorization p) rp
    exact (show (U+V).factorization p % r ≤ r-1 by omega).trans (Nat.le_mul_of_pos_left _ v)
  · have ord := odd_linear_multiplicity up co od pp pl
    rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd pd,add_zero] at ord
    rw [← ord, Nat.mul_mod_right]
    exact Nat.zero_le _

theorem prime_to_index_linear_power {U V d C r : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (un : (U+V).Coprime d) (eq : U^d+V^d=C^r) :
    ∃ w : ℕ, U+V=w^r := by
  apply (power_iff_factorization (by positivity)).2
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have pl := Nat.dvd_of_mem_primeFactors hp
  have pd : ¬ p ∣ d := fun pd => pp.not_dvd_one (un.gcd_eq_one ▸ Nat.dvd_gcd pl pd)
  have val := odd_linear_multiplicity up co od pp pl
  rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd pd,add_zero] at val
  exact ⟨_,val.symm⟩

/-- A common odd index creates a second power gap on the linear factor.
If U=a^r and d is coprime to U+V, V must bridge the full gap above a^r. -/
theorem prime_to_index_gap {a V d C r : ℕ} (ap : 0 < a) (vp : 0 < V)
    (co : a.Coprime V) (od : Odd d) (un : (a^r+V).Coprime d)
    (eq : (a^r)^d+V^d=C^r) :
    (a+1)^r ≤ a^r+V := by
  obtain ⟨w, hw⟩ := prime_to_index_linear_power (pow_pos ap r) (co.pow_left r) od un eq
  have aw : a<w := by
    by_contra! h
    have := Nat.pow_le_pow_left h r
    omega
  exact hw ▸ Nat.pow_le_pow_left aw r

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- For every prime of the linear factor the entire complementary valuation is
known before testing whether the output is a power. -/
theorem odd_quotient_multiplicity {U V d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (pp : p.Prime) (pd : p ∣ U+V) :
    ((U^d+V^d)/(U+V)).factorization p = d.factorization p := by
  have dv := od.nat_add_dvd_pow_add_pow U V
  have npos : 0 < U^d+V^d := by positivity
  have qp := Nat.div_pos (Nat.le_of_dvd npos dv) (show 0<U+V by positivity)
  have fac := congrArg (fun n : ℕ => n.factorization p) (Nat.div_mul_cancel dv)
  simp only [Nat.factorization_mul qp.ne' (show U+V≠0 by positivity), Finsupp.add_apply] at fac
  have val := odd_linear_multiplicity up co od pp pd
  omega

/-- The gcd of the two cyclotomic factors equals the gcd of the linear
factor with d, for every odd common index d. -/
theorem odd_linear_quotient_gcd {U V d : ℕ} (up : 0 < U) (co : U.Coprime V) (od : Odd d) :
    (U+V).gcd ((U^d+V^d)/(U+V)) = (U+V).gcd d := by
  have lp : 0 < U+V := by positivity
  have qp := Nat.div_pos (Nat.le_of_dvd (show 0 < U^d+V^d by positivity) (od.nat_add_dvd_pow_add_pow U V)) lp
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ lp).ne' (Nat.gcd_pos_of_pos_left _ lp).ne'
  intro p
  simp only [Nat.factorization_gcd lp.ne' qp.ne', Nat.factorization_gcd lp.ne' od.pos.ne', Finsupp.inf_apply]
  by_cases ph : p ∈ (U+V).primeFactors
  · rw [odd_quotient_multiplicity up co od (Nat.prime_of_mem_primeFactors ph) (Nat.dvd_of_mem_primeFactors ph)]
  · have h0 : (U+V).factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using ph)
    simp [h0]

end BealLayers.LocalGlobal

/-! A finite set of candidate outputs needs at most one distinguishing prime
per failing member. The same primes work for all candidates at once. -/

namespace BealLayers.LocalGlobal

/-- A certificate with at most one supporting bad prime per nonpower. Both
the outputs and the target exponents may vary with the index. -/
theorem finite_family_witness_primes {α : Type*} (F : Finset α) (V k : α → ℕ)
    (pos : ∀ a ∈ F, 0 < V a) :
    ∃ S : Finset ℕ, S.card ≤ F.card ∧
      (∀ p ∈ S, p.Prime ∧ ∃ a ∈ F, p ∣ V a) ∧
      ∀ a ∈ F, (¬∃ c : ℕ, V a = c^(k a)) →
        ∃ p ∈ S, p ∈ (V a).primeFactors ∧ ¬k a ∣ (V a).factorization p := by
  classical
  let bad := F.filter (fun a => ¬∃ c : ℕ, V a = c^(k a))
  have witness (a : α) (ha : a∈bad) :
      ∃ p ∈ (V a).primeFactors, ¬k a ∣ (V a).factorization p := by
    obtain ⟨mem,fail⟩ := Finset.mem_filter.mp ha
    obtain ⟨p,hp,ord,_⟩ := nonpower_has_precision_witness (pos a mem) fail
    exact ⟨p,hp,ord⟩
  let pick (a : {a // a ∈ bad}) := Classical.choose (witness a a.prop)
  let S := bad.attach.image pick
  have bound : S.card ≤ bad.attach.card := Finset.card_image_le
  refine ⟨S, ?_, ?_, ?_⟩
  · exact (by simpa only [Finset.card_attach] using bound : S.card ≤ bad.card).trans
      (Finset.card_filter_le ..)
  · intro p hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    have h := (Classical.choose_spec (witness a a.prop)).1
    exact ⟨Nat.prime_of_mem_primeFactors h, a, (Finset.mem_filter.mp a.prop).1,
      Nat.dvd_of_mem_primeFactors h⟩
  · intro a ha no
    let a' : {a // a ∈ bad} := ⟨a,Finset.mem_filter.mpr ⟨ha,no⟩⟩
    exact ⟨pick a',Finset.mem_image.mpr ⟨a',Finset.mem_attach _ _,rfl⟩,
      Classical.choose_spec (witness a' a'.prop)⟩

/-- The same finite prime set detects powers by p-adic roots and by finite
congruences, for every member of the candidate family. -/
theorem finite_family_exact_tests {α : Type*} (F : Finset α) (V k : α → ℕ)
    (pos : ∀ a ∈ F, 0 < V a) :
    ∃ S : Finset ℕ, S.card ≤ F.card ∧ (∀ p ∈ S, p.Prime) ∧
      ∀ a ∈ F,
        ((∀ p ∈ S, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (V a : ℤ_[p]) = z^(k a)) ↔
          ∃ c : ℕ, V a = c^(k a)) ∧
        ((∀ p ∈ S, ∃ x : ℕ, x^(k a) ≡ V a [MOD p^((V a).factorization p + 1)]) ↔
          ∃ c : ℕ, V a = c^(k a)) := by
  classical
  obtain ⟨S,bound,primes,witness⟩ := finite_family_witness_primes F V k pos
  refine ⟨S,bound,fun p hp => (primes p hp).1,?_⟩
  intro a ha
  constructor
  · constructor
    · intro localRoots
      by_contra fail
      obtain ⟨p,hs,hp,ord⟩ := witness a ha fail
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      obtain ⟨z,hz⟩ := localRoots p hs inferInstance
      exact ord ⟨z.valuation,multiplicity_of_local_root hz⟩
    · rintro ⟨c,hc⟩ p _ _
      exact ⟨(c : ℤ_[p]), by rw [hc,Nat.cast_pow]⟩
  · constructor
    · intro residues
      by_contra fail
      obtain ⟨p,hs,hp,ord⟩ := witness a ha fail
      obtain ⟨x,hx⟩ := residues p hs
      exact ord ⟨x.factorization p,multiplicity_of_root_congruence (pos a ha)
        (Nat.prime_of_mem_primeFactors hp) hx⟩
    · rintro ⟨c,hc⟩ p _
      exact ⟨c,hc ▸ Nat.ModEq.refl _⟩

/-- Even if the chosen member varies with the tested primes, locally
soluble members for every finite prime set in a fixed finite family imply a
single globally soluble member. -/
theorem finite_family_local_global {α : Type*} (F : Finset α) (V k : α → ℕ)
    (pos : ∀ a ∈ F, 0 < V a) :
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ a ∈ F,
      ∀ p ∈ S, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (V a : ℤ_[p]) = z^(k a)) ↔
    ∃ a ∈ F, ∃ c : ℕ, V a = c^(k a) := by
  constructor
  · intro tests
    obtain ⟨S,_,primes,detector⟩ := finite_family_exact_tests F V k pos
    obtain ⟨a,ha,roots⟩ := tests S primes
    exact ⟨a,ha,((detector a ha).1).mp roots⟩
  · rintro ⟨a,ha,c,hc⟩ S _
    refine ⟨a,ha,?_⟩
    intro p _ _
    exact ⟨(c : ℤ_[p]),by rw [hc,Nat.cast_pow]⟩

/-- Applied to any finite selection of positive H2 inputs, including a
primitive selection cut out by a ratio interval or extra layer marks. -/
theorem finite_ray_family_local_global (F : Finset (ℕ × ℕ)) (i j r : ℕ)
    (pos : ∀ a ∈ F, 0 < a.1) :
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ a ∈ F,
      ∀ p ∈ S, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p],
        (a.1 : ℤ_[p])^i+(a.2 : ℤ_[p])^j=z^r) ↔
    ∃ a ∈ F, ∃ c : ℕ, a.1^i+a.2^j=c^r := by
  have positive (a : ℕ × ℕ) (mem : a ∈ F) : 0 < a.1^i + a.2^j :=
    Nat.add_pos_left (pow_pos (pos a mem) i) _
  simpa only [Nat.cast_add,Nat.cast_pow] using finite_family_local_global F
    (fun a => a.1^i+a.2^j) (fun _ => r) positive

/-- A positive height bound gives an explicit (possibly larger) set: testing
every prime at most H to the i plus H to the j suffices for all such inputs. -/
theorem bounded_ray_prime_cutoff {A B H i j r : ℕ} (ap : 0 < A) (ah : A ≤ H) (bh : B ≤ H) :
    (∃ c : ℕ, A^i+B^j=c^r) ↔
    ∀ p : ℕ, ∀ _hp : Fact p.Prime, p ≤ H^i+H^j →
      ∃ z : ℤ_[p], (A : ℤ_[p])^i+(B : ℤ_[p])^j=z^r := by
  constructor
  · rintro ⟨c,eq⟩ p _ _
    refine ⟨(c : ℤ_[p]), ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, eq, Nat.cast_pow]
  · intro tests
    apply (power_sum_iff_support_roots ap).2
    intro p hp inst
    have size : p ≤ A^i+B^j := Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_primeFactors hp)
    exact tests p inst (size.trans (Nat.add_le_add (Nat.pow_le_pow_left ah _) (Nat.pow_le_pow_left bh _)))

end BealLayers.LocalGlobal

/-! When can a continuous p-adic rule select the ordinary positive root on
all integral perfect powers? The domain is the actual p-adic power image. -/

namespace BealLayers.LocalGlobal
variable {p : ℕ} [Fact p.Prime]

abbrev PowerImage (p r : ℕ) [Fact p.Prime] := Set.range (fun x : ℤ_[p] => x^r)

noncomputable def powerPoint (r : ℕ) (x : ℤ_[p]) : PowerImage p r := ⟨x^r,x,rfl⟩

theorem continuous_selector_iff_injective (r : ℕ) :
    (∃ f : PowerImage p r → ℤ_[p], Continuous f ∧
      ∀ n : ℕ, 0 < n → f (powerPoint r (n : ℤ_[p])) = (n : ℤ_[p])) ↔
        Function.Injective (fun x : ℤ_[p] => x^r) := by
  have cont : Continuous (powerPoint (p:=p) r) := (continuous_id.pow r).subtype_mk _
  constructor
  · rintro ⟨f,hf,rule⟩
    have all : (fun x : ℤ_[p] => f (powerPoint r (x+1))) = fun x => x+1 := by
      apply PadicInt.denseRange_natCast.equalizer ((hf.comp cont).comp (continuous_id.add continuous_const))
        (continuous_id.add continuous_const)
      funext n
      change f (powerPoint r ((n:ℤ_[p])+1))=(n:ℤ_[p])+1
      simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one] using rule (n+1) (Nat.succ_pos _)
    have inv (x : ℤ_[p]) : f (powerPoint r x)=x := by
      simpa only [sub_add_cancel] using congrFun all (x-1)
    intro x y e
    exact (inv x).symm.trans ((congrArg f (Subtype.ext e)).trans (inv y))
  · intro inj
    have emb := (continuous_id.pow r : Continuous (fun x : ℤ_[p] => x^r)).isClosedEmbedding inj
    let h := emb.isEmbedding.toHomeomorph
    refine ⟨h.symm,h.symm.continuous,fun n _ => ?_⟩
    exact h.symm_apply_apply (n:ℤ_[p])

theorem no_even_continuous_positive_selector {r : ℕ} (even : Even r) :
    ¬∃ f : PowerImage p r → ℤ_[p], Continuous f ∧
      ∀ n : ℕ, 0<n → f (powerPoint r (n:ℤ_[p]))=(n:ℤ_[p]) := by
  intro h
  have inj := (continuous_selector_iff_injective r).mp h
  have eq : (-1:ℤ_[p])^r = (1:ℤ_[p])^r := by simpa using even.neg_pow (1:ℤ_[p])
  have z := inj eq
  norm_num at z

end BealLayers.LocalGlobal

/-! Exact roots-of-unity ambiguity for powers in the p-adic integers. -/
namespace BealLayers.RootGluing

variable {p : ℕ} [hp : Fact p.Prime]

private theorem reduction_close (x y : ℤ_[p]) :
    PadicInt.toZMod x = PadicInt.toZMod y ↔ ‖x-y‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, map_sub, sub_eq_zero]

/-- Simple finite-field roots of 1 lift with their specified residue. -/
theorem lift_residue_unity {d : ℕ} (primeToP : ¬p ∣ d) (u : (ZMod p)ˣ) (ud : u^d=1) :
    ∃ z : ℤ_[p], z^d=1 ∧ PadicInt.toZMod z=(u : ZMod p) := by
  let a : ℤ_[p] := (u.val.val : ℕ)
  have red : PadicInt.toZMod a = (u : ZMod p) := by
    dsimp [a]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have vpow : (u : ZMod p)^d=1 := congrArg Units.val ud
  have fa : ‖a^d-1‖<1 := (reduction_close _ _).mp (by rw [map_pow,red,vpow,map_one])
  have au : ‖a‖=1 := by
    have pos := PadicInt.norm_le_one a
    by_contra h
    have small : ‖a-0‖<1 := by simpa using lt_of_le_of_ne pos h
    have zero := (reduction_close _ _).mpr small
    rw [red,map_zero] at zero
    exact u.ne_zero zero
  let F : Polynomial ℤ_[p] := Polynomial.X^d - 1
  have ev (x : ℤ_[p]) : F.aeval x = x^d-1 := by simp [F]
  have der : ‖F.derivative.aeval a‖=1 := by
    simp [F, Polynomial.derivative_X_pow, norm_mul, norm_pow, au,
      PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr primeToP)]
  obtain ⟨z, eq, dist, _, _⟩ := hensels_lemma (F:=F) (a:=a)
    (by simpa only [der,ev,one_pow] using fa)
  exact ⟨z,sub_eq_zero.mp ((ev z).symm.trans eq),
    ((reduction_close _ _).mpr (by simpa only [der] using dist)).trans red⟩

/-- Every divisor d of p−1 is realized as the exact order of a p-adic unit. -/
theorem exists_padic_exact_order {d : ℕ} (divides : d ∣ p-1) : ∃ z : ℤ_[p], orderOf z=d := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out] at hg
  have pos : 0<p-1 := by have := hp.out.two_le; omega
  let a := (p-1)/d
  have da : a ∣ p-1 := ⟨d, (Nat.div_mul_cancel divides).symm⟩
  have ap : 0<a := Nat.div_pos (Nat.le_of_dvd pos divides) (Nat.pos_of_dvd_of_pos divides pos)
  let u := g^a
  have hu : orderOf u=d := by
    rw [show u=g^a from rfl,orderOf_pow_of_dvd ap.ne' (hg ▸ da),hg]
    exact Nat.div_div_self divides pos.ne'
  have dp : ¬p∣d := by
    intro pd
    have h := pd.trans divides
    have := Nat.le_of_dvd pos h
    omega
  obtain ⟨z,zd,rz⟩ := lift_residue_unity dp u (hu ▸ pow_orderOf_eq_one u)
  refine ⟨z, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one zd) ?_⟩
  rw [←hu]
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val,Units.val_one,←rz,←map_pow,pow_orderOf_eq_one,map_one]

private theorem principal_prime_torsion {q : ℕ} (qp : q.Prime)
    (allowed : p≠2 ∨ q≠2) {z : ℤ_[p]} (red : PadicInt.toZMod z=1) (eq : z^q=1) : z=1 := by
  by_contra neq
  have hxy : (p : ℤ_[p]) ∣ z-1 :=
    (PadicInt.norm_lt_one_iff_dvd _).mp ((reduction_close _ _).mp (by simpa using red))
  have pr : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have hx : ¬ (p : ℤ_[p]) ∣ z := by
    intro hd
    exact pr.not_dvd_one (by simpa using (dvd_sub hd hxy))
  have geom : (∑ i ∈ Finset.range q, z^i*(1 : ℤ_[p])^(q-1-i))=0 := by
    apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range q,z^i*(1 : ℤ_[p])^(q-1-i))*(z-1)=0 by
      rw [geom_sum₂_mul,eq,one_pow,sub_self])).resolve_right
    exact sub_ne_zero.mpr neq
  by_cases ep : q=p
  · subst q
    have odd : Odd p := hp.out.odd_of_ne_two (allowed.elim id id)
    have h := emultiplicity_geom_sum₂_eq_one pr odd hxy hx
    rw [geom] at h
    simpa using h
  · have nd : ¬ (p : ℤ_[p]) ∣ (q : ℤ_[p]) := by
      intro hd
      have dvd : p∣q := PadicInt.norm_natCast_lt_one_iff.mp ((PadicInt.norm_lt_one_iff_dvd _).mpr hd)
      exact ep (((Nat.prime_dvd_prime_iff_eq hp.out qp).mp dvd).symm)
    have h := not_dvd_geom_sum₂ pr hxy hx nd
    exact h (geom ▸ dvd_zero _)

private theorem principal_torsion {r : ℕ} (hr : 0<r) (allowed : p≠2 ∨ Odd r)
    {z : ℤ_[p]} (red : PadicInt.toZMod z=1) (eq : z^r=1) : z=1 := by
  induction r using Nat.strong_induction_on generalizing z with
  | h r ih =>
    by_cases one : r=1
    · simpa [one] using eq
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨d, e⟩ := qd
    have dp : 0<d := Nat.pos_of_dvd_of_pos (show d∣r from ⟨q,e.trans (mul_comm ..)⟩) hr
    have small : d<r := by rw [e]; nlinarith [qp.two_le]
    have aq : p≠2 ∨ q≠2 := allowed.imp_right (fun odd hq => odd.not_two_dvd_nat ⟨d,by simpa [hq] using e⟩)
    have ad : p≠2 ∨ Odd d := allowed.imp_right (fun odd =>
      (Nat.odd_mul.mp (e ▸ odd)).2)
    have zd : (z^d)^q=1 := by rw [←pow_mul,mul_comm,←e,eq]
    have lift := principal_prime_torsion qp aq (z:=z^d) (by rw [map_pow,red,one_pow]) zd
    exact ih d small dp ad red lift

/-- Classification of the ambiguity of an r-th root of unity. -/
theorem padic_unity_iff {r : ℕ} (hr : 0<r) :
    (∀ z : ℤ_[p], z^r=1 → z=1) ↔ r.Coprime (p-1) ∧ (p≠2 ∨ Odd r) := by
  constructor
  · intro H
    constructor
    · change r.gcd (p-1)=1
      obtain ⟨z,zo⟩ := exists_padic_exact_order (p:=p) (Nat.gcd_dvd_right r (p-1))
      obtain ⟨t,ht⟩ := Nat.gcd_dvd_left r (p-1)
      have eq : z^r=1 := by conv_lhs => rw [ht,←zo,pow_mul,pow_orderOf_eq_one,one_pow]
      exact zo ▸ orderOf_eq_one_iff.mpr (H z eq)
    · by_cases e : Odd r
      · exact Or.inr e
      · obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp e
        have eq : (-1 : ℤ_[p])^r=1 := by rw [ht,←two_mul,pow_mul]; norm_num
        have bad := H (-1) eq
        have : (-1:ℤ)=1 := by exact_mod_cast bad
        omega
  · rintro ⟨co, allowed⟩ z eq
    have rz := congrArg (PadicInt.toZMod (p:=p)) eq
    rw [map_pow,map_one] at rz
    have nz : PadicInt.toZMod z≠0 := by intro h; rw [h,zero_pow hr.ne'] at rz; exact zero_ne_one rz
    have red := (pow_eq_one_iff_of_coprime co).mp ⟨rz,ZMod.pow_card_sub_one_eq_one nz⟩
    exact principal_torsion hr allowed red eq

/-- The power map is injective on the full ring (including roots of nonunit
targets) precisely when its kernel of roots of unity is trivial. -/
theorem padic_power_injective_iff {r : ℕ} (hr : 0<r) :
    Function.Injective (fun x : ℤ_[p] => x^r) ↔ r.Coprime (p-1) ∧ (p≠2 ∨ Odd r) := by
  constructor
  · intro inj
    apply (padic_unity_iff hr).mp
    intro z hz
    exact inj (by simpa only [one_pow] using hz)
  · intro marks x y eq
    change x^r=y^r at eq
    by_cases zero : y=0
    · rw [zero,zero_pow hr.ne'] at eq
      rw [zero]
      by_contra h
      exact pow_ne_zero r h eq
    have yn : (y : ℚ_[p])≠0 := by
      intro h
      apply zero
      exact Subtype.ext h
    have powers : (x : ℚ_[p])^r=(y : ℚ_[p])^r := by
      exact congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) eq
    have normeq : ‖(x : ℚ_[p])‖ = ‖(y : ℚ_[p])‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hr.ne').mp
      simpa only [norm_pow] using congrArg norm powers
    let u : ℤ_[p] := ⟨(x : ℚ_[p])/(y : ℚ_[p]), by rw [norm_div,normeq,div_self (norm_ne_zero_iff.mpr yn)]⟩
    have ur : u^r=1 := by
      apply Subtype.ext
      change ((x : ℚ_[p])/(y : ℚ_[p]))^r=1
      rw [div_pow, powers, div_self (pow_ne_zero _ yn)]
    have unity := (padic_unity_iff hr).mpr marks u ur
    have ratio : (x : ℚ_[p])/(y : ℚ_[p])=1 := congrArg Subtype.val unity
    exact Subtype.ext ((div_eq_one_iff_eq yn).mp ratio)

end BealLayers.RootGluing

namespace BealLayers.LocalGlobal
variable {p : ℕ} [Fact p.Prime]

/-- The branch obtained by taking the ordinary positive root on every
natural perfect power extends continuously to the local power image
exactly at the places described by the residue characteristic. -/
theorem continuous_positive_selector_iff {r : ℕ} (hr : 0 < r) :
    (∃ f : PowerImage p r → ℤ_[p], Continuous f ∧
      ∀ n : ℕ, 0 < n → f (powerPoint r (n:ℤ_[p]))=(n:ℤ_[p])) ↔
      r.Coprime (p-1) ∧ (p ≠ 2 ∨ Odd r) :=
  (continuous_selector_iff_injective r).trans (RootGluing.padic_power_injective_iff hr)

/-- At a fixed nonzero positive integral power, every local branch is the
positive root exactly when there is no nontrivial local root of unity. -/
theorem every_branch_agrees_iff {b r : ℕ} (hb : 0 < b) (hr : 0 < r) :
    (∀ z : ℤ_[p], z^r=(b:ℤ_[p])^r → z=b) ↔ r.Coprime (p-1) ∧ (p≠2 ∨ Odd r) := by
  constructor
  · intro rule
    apply (RootGluing.padic_unity_iff hr).mp
    intro u hu
    have same := rule (u*b) (by rw [mul_pow,hu,one_mul])
    have bn : (b:ℤ_[p])≠0 := by exact_mod_cast hb.ne'
    exact mul_right_cancel₀ bn (by simpa using (show u*(b:ℤ_[p])=1*(b:ℤ_[p]) by simpa using same))
  · intro condition z eq
    exact (RootGluing.padic_power_injective_iff hr).mpr condition eq

/-- Support roots fix the integer root. The arithmetic condition on an
arbitrary comparison set is necessary and sufficient to allow *every*
choice of local branches to agree there with that same positive root. -/
theorem automatic_diagonal_gluing {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (witness : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N:ℤ_[p])=z^r)
    (S : Set Nat.Primes) :
    ∃! b : ℕ, N=b^r ∧
      ((∀ p ∈ S, ∀ _hp : Fact p.val.Prime, ∀ z:ℤ_[p.val], z^r=(N:ℤ_[p.val]) → z=b) ↔
       ∀ p ∈ S, r.Coprime (p.val-1) ∧ (p.val≠2 ∨ Odd r)) := by
  obtain ⟨b,eq,unique⟩ := unique_root_on_support hN hr witness
  have hb : 0<b := by
    by_contra! hz
    simp only [Nat.le_zero.mp hz, zero_pow hr.ne'] at eq
    omega
  refine ⟨b,⟨eq,?_⟩,fun c hc => unique c hc.1⟩
  constructor
  · intro all p hp
    let : Fact p.val.Prime := ⟨p.prop⟩
    apply (every_branch_agrees_iff (p:=p.val) hb hr).mp
    simpa only [eq,Nat.cast_pow] using all p hp inferInstance
  · intro all p hp fact
    let : Fact p.val.Prime := fact
    simpa only [eq,Nat.cast_pow] using (every_branch_agrees_iff (p:=p.val) hb hr).mpr (all p hp)

end BealLayers.LocalGlobal

/-! Simultaneous continuous root selection on a finite product of p-adic places. -/
namespace BealLayers.RootGluing
open Filter
open scoped Topology

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev LocalTuple (S : Finset Nat.Primes) := (p : S) → ℤ_[p.val.val]

abbrev LocalImages (S : Finset Nat.Primes) (r : ℕ) :=
  (p : S) → BealLayers.LocalGlobal.PowerImage p.val.val r

noncomputable def diagonal (S : Finset Nat.Primes) (n : ℕ) : LocalTuple S := fun _ => n

noncomputable def jointPower (S : Finset Nat.Primes) (r : ℕ) (x : LocalTuple S) :
    LocalImages S r := fun p => BealLayers.LocalGlobal.powerPoint r (x p)

/-- Positive integer approximants to all prescribed coordinates can be
chosen as a single sequence, by CRT at successively increasing precisions. -/
theorem simultaneous_positive_approximation (S : Finset Nat.Primes) (x : LocalTuple S) :
    ∃ b : ℕ → ℕ, (∀ n, 0 < b n) ∧ Tendsto (fun n => diagonal S (b n)) atTop (𝓝 x) := by
  classical
  let z : Branches := fun p => if h : p ∈ S then x ⟨p,h⟩-1 else 0
  let a := fun n => representative S.toList S.nodup_toList z (fun _ => n)
  refine ⟨fun n => a n + 1,fun _ => Nat.succ_pos _,tendsto_pi_nhds.mpr ?_⟩
  intro p
  have spec (n : ℕ) : PadicInt.toZModPow n ((a n + 1 : ℕ) : ℤ_[p.val.val]) =
      PadicInt.toZModPow n (x p) := by
    have e := (representative_spec S.toList S.nodup_toList z (fun _ => n)).2
      p.val (Finset.mem_toList.mpr p.property)
    change (a n : ZMod (p.val.val^n)) = _ at e
    simp [z,p.property] at e
    rw [map_natCast,Nat.cast_add,Nat.cast_one,e,sub_add_cancel]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have pos : 1 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.one_lt
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p.val.val : ℝ)⁻¹)
      (inv_nonneg.mpr (by positivity)) (inv_lt_one_of_one_lt₀ pos))
  change dist ((a n+1 : ℕ) : ℤ_[p.val.val]) (x p) ≤ _
  rw [dist_eq_norm, inv_pow, ← zpow_natCast, ← zpow_neg,
    PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, spec, sub_self]

theorem positive_diagonal_dense (S : Finset Nat.Primes) :
    DenseRange (fun n : ℕ => diagonal S (n+1)) := by
  intro x
  obtain ⟨b,hb,ht⟩ := simultaneous_positive_approximation S x
  apply mem_closure_of_tendsto ht (Eventually.of_forall ?_)
  intro n
  exact ⟨b n-1,congrArg (diagonal S) (by have := hb n; omega)⟩

/-- Allowing a rule to depend jointly on all the powered coordinates does
not remove a branch ambiguity in any one coordinate. -/
theorem joint_continuous_selector_iff (S : Finset Nat.Primes) {r : ℕ} (hr : 0<r) :
    (∃ f : LocalImages S r → LocalTuple S, Continuous f ∧
      ∀ n : ℕ, 0<n → f (jointPower S r (diagonal S n))=diagonal S n) ↔
      ∀ p : S, r.Coprime (p.val.val-1) ∧ (p.val.val≠2 ∨ Odd r) := by
  classical
  have cont : Continuous (jointPower S r) :=
    continuous_pi fun p => ((continuous_apply p).pow r).subtype_mk _
  constructor
  · rintro ⟨f,hf,rule⟩
    have all : (fun x : LocalTuple S => f (jointPower S r x))=id := by
      apply (positive_diagonal_dense S).equalizer (hf.comp cont) continuous_id
      funext n
      exact rule (n+1) (Nat.succ_pos n)
    have injective : Function.Injective (jointPower S r) := by
      intro u v eq
      calc u = f (jointPower S r u) := (congrFun all u).symm
           _ = f (jointPower S r v) := congrArg f eq
           _ = v := congrFun all v
    intro p
    apply (padic_power_injective_iff hr).mp
    intro a b h
    let replace := fun t : ℤ_[p.val.val] => Function.update (fun q : S => (0 : ℤ_[q.val.val])) p t
    have eq : jointPower S r (replace a) = jointPower S r (replace b) := by
      funext q
      apply Subtype.ext
      by_cases e : q=p
      · subst q
        simpa [jointPower,BealLayers.LocalGlobal.powerPoint,replace] using h
      · simp [jointPower,BealLayers.LocalGlobal.powerPoint,replace,Function.update_of_ne e]
    simpa [replace] using congrFun (injective eq) p
  · intro marks
    have selectors (p : S) := (BealLayers.LocalGlobal.continuous_selector_iff_injective
      (p := p.val.val) r).mpr ((padic_power_injective_iff hr).mpr (marks p))
    choose f hf spec using selectors
    refine ⟨fun y p => f p (y p),continuous_pi (fun p => (hf p).comp (continuous_apply p)),?_⟩
    intro n hn
    funext p
    exact spec p n hn

end BealLayers.RootGluing

/-! A uniform radical bound for a positive power-marked additive ray. -/

namespace BealLayers.ConicRadical

open UniqueFactorizationMonoid

/-- The sharp weighted product bound along the line x+y=Z. -/
theorem weighted_chord (x y : ℕ) :
    7^7 * (x^3 * y^4) ≤ 3^3 * 4^4 * (x+y)^7 := by
  have weighted (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      7^7 * (a^3*b^4) ≤ 3^3*4^4*(a+b)^7 := by
    have identity : 3^3*4^4*(a+b)^7 - 7^7*(a^3*b^4) =
        (4*a-3*b)^2 * (432*a^5 + 3672*a^4*b + 14337*a^3*b^2 +
          34560*a^2*b^3 + 7424*a*b^4 + 768*b^5) := by ring
    apply sub_nonneg.mp
    rw [identity]
    positivity
  exact_mod_cast weighted (x:ℤ) (y:ℤ) (by positivity) (by positivity)

private theorem base_bound {a k l : ℕ} (positive : 0 < a) (exp : 12 ≤ k*l) :
    a^12 ≤ (a^k)^l := by
  rw [←pow_mul]
  exact Nat.pow_le_pow_right positive exp

/-- Every positive power-marked additive ray with all three exponents at
least three satisfies the same radical bound, including unit inputs. -/
theorem marked_ray_radical_bound {X Y Z A B C i j r : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (sum : X+Y=Z) (hi : 3 ≤ i) (hj : 3 ≤ j) (hr : 3 ≤ r)
    (ax : X=A^i) (by_ : Y=B^j) (cz : Z=C^r) :
    7^7 * (radical (X*Y*Z))^12 ≤ 3^3 * 4^4 * Z^11 := by
  have hz : 0 < Z := sum ▸ add_pos hx hy
  have base_pos {a n v : ℕ} (hv : 0 < v) (h : v=a^n) (hn : n ≠ 0) : 0 < a := by
    by_contra! bad
    rw [h,Nat.eq_zero_of_le_zero bad,zero_pow hn] at hv
    omega
  have ap := base_pos hx ax (by omega)
  have bp := base_pos hy by_ (by omega)
  have cp := base_pos hz cz (by omega)
  have prod : radical (X*Y*Z) ∣ A*B*C := by
    apply dvd_trans radical_mul_dvd
    apply Nat.mul_dvd_mul
    · apply dvd_trans radical_mul_dvd
      apply Nat.mul_dvd_mul
      · rw [ax,radical_pow A (by omega : i ≠ 0)]
        exact radical_dvd_self
      · rw [by_,radical_pow B (by omega : j ≠ 0)]
        exact radical_dvd_self
    · rw [cz,radical_pow C (by omega : r ≠ 0)]
      exact radical_dvd_self
  have rad := Nat.pow_le_pow_left (Nat.le_of_dvd (mul_pos (mul_pos ap bp) cp) prod) 12
  rw [mul_pow,mul_pow] at rad
  have box {u v w : ℕ} (hu : 12 ≤ i*u) (hv : 12 ≤ j*v) (hw : 12 ≤ r*w) :
      radical (X*Y*Z)^12 ≤ X^u*Y^v*Z^w := by
    rw [ax,by_,cz] at rad ⊢
    exact rad.trans (Nat.mul_le_mul (Nat.mul_le_mul (base_bound ap hu) (base_bound bp hv))
      (base_bound cp hw))
  have finish {U V : ℕ} (add : U+V=Z)
      (bound : radical (X*Y*Z)^12 ≤ U^3*V^4*Z^4) :
      7^7 * radical (X*Y*Z)^12 ≤ 3^3*4^4*Z^11 := by
    calc
      _ ≤ 7^7*(U^3*V^4*Z^4) := Nat.mul_le_mul_left _ bound
      _ = (7^7*(U^3*V^4))*Z^4 := by ring
      _ ≤ (3^3*4^4*(U+V)^7)*Z^4 := Nat.mul_le_mul_right _ (weighted_chord U V)
      _ = _ := by rw [add];ring
  by_cases fi : 4 ≤ i
  · exact finish sum (box (u:=3) (v:=4) (w:=4) (by omega) (by omega) (by omega))
  by_cases fj : 4 ≤ j
  · apply finish ((Nat.add_comm Y X).trans sum)
    simpa only [Nat.mul_comm (Y^3) (X^4)] using
      box (u:=4) (v:=3) (w:=4) (by omega) (by omega) (by omega)
  by_cases fr : 4 ≤ r
  · apply finish sum
    calc
      radical (X*Y*Z)^12 ≤ X^4*Y^4*Z^3 := box (by omega) (by omega) (by omega)
      _ = (X^3*Y^4*Z^3)*X := by ring
      _ ≤ (X^3*Y^4*Z^3)*Z := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · have ei : i=3 := by omega
    have ej : j=3 := by omega
    have er : r=3 := by omega
    subst i
    subst j
    subst r
    exact (fermatLastTheoremThree A B C ap.ne' bp.ne' cp.ne'
      (by simpa only [ax,by_,cz] using sum)).elim

/-- Equality in the radical bound is impossible already at the prime seven:
the order of its left side is 7 or 19, while that of the right side is
divisible by 11. -/
theorem marked_ray_radical_strict {X Y Z A B C i j r : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (sum : X+Y=Z) (hi : 3 ≤ i) (hj : 3 ≤ j) (hr : 3 ≤ r)
    (ax : X=A^i) (by_ : Y=B^j) (cz : Z=C^r) :
    7^7 * (radical (X*Y*Z))^12 < 3^3 * 4^4 * Z^11 := by
  apply lt_of_le_of_ne (marked_ray_radical_bound hx hy sum hi hj hr ax by_ cz)
  intro equal
  have hz : 0 < Z := sum ▸ add_pos hx hy
  have cap : (radical (X*Y*Z)).factorization 7 ≤ 1 :=
    squarefree_radical.natFactorization_le_one _
  have ord (x y : ℕ) (xb : x ≤ 1) : 7+12*x ≠ 11*y := by omega
  apply ord _ (Z.factorization 7) cap
  calc
    _ = (7^7 * (radical (X*Y*Z))^12).factorization 7 := by
      simp only [Nat.factorization_mul (show (7:ℕ)^7 ≠ 0 by decide)
        (pow_ne_zero _ (radical_ne_zero (a:=X*Y*Z))), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (by decide : Nat.Prime 7).factorization_self, mul_one]
    _ = (3^3*4^4*Z^11).factorization 7 := congrArg (fun n : ℕ => n.factorization 7) equal
    _ = _ := by
      rw [Nat.factorization_mul (show (3:ℕ)^3*4^4 ≠ 0 by decide) (pow_ne_zero _ hz.ne'),
        Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬7∣3^3*4^4)]
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,zero_add]

end BealLayers.ConicRadical

/-! A finite lifting test for actual roots at a single prescribed prime. -/

namespace BealLayers.LocalGlobal

variable {p : ℕ} [hp : Fact p.Prime]

/-- Any exact p-adic root determines a natural residue root at every precision. -/
theorem local_root_reduces {N r : ℕ} (k : ℕ) {z : ℤ_[p]} (hz : z^r=(N:ℤ_[p])) :
    ∃ b : ℕ, b^r ≡ N [MOD p^k] := by
  let u := PadicInt.toZModPow k z
  refine ⟨u.val, (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_pow, ZMod.natCast_zmod_val]
  simpa only [u, map_pow, map_natCast] using congrArg (PadicInt.toZModPow k) hz

private theorem valuation_nat (b : ℕ) : (b:ℤ_[p]).valuation = b.factorization p := by
  apply Int.ofNat_inj.mp
  rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast,
    Nat.factorization_def b hp.out]

/-- A finite depth that both fixes the valuation of the trial root and makes
the strict Hensel inequality hold, even if p divides r or N. -/
def henselDepth (p N r : ℕ) : ℕ :=
  let e := N.factorization p
  let t := r.factorization p + (r-1)*(e/r)
  max e (2*t) + 1

theorem local_root_iff_hensel_depth {N r : ℕ} (np : 0 < N) (rp : 0 < r) :
    (∃ z : ℤ_[p], z^r=(N:ℤ_[p])) ↔ ∃ b : ℕ, b^r ≡ N [MOD p^(henselDepth p N r)] := by
  constructor
  · rintro ⟨z,hz⟩
    exact local_root_reduces _ hz
  · rintro ⟨b,hb⟩
    let e := N.factorization p
    let t := r.factorization p + (r-1)*(e/r)
    let k := henselDepth p N r
    have ek : e+1 ≤ k := Nat.succ_le_succ (le_max_left _ _)
    have tk : 2*t < k := Nat.lt_succ_of_le (le_max_right _ _)
    have first : b^r ≡ N [MOD p^(e+1)] := hb.of_dvd (pow_dvd_pow p ek)
    have order := multiplicity_of_root_congruence np hp.out first
    have vb : b.factorization p = e/r := by
      dsimp [e]
      rw [order, Nat.mul_div_cancel_left _ rp]
    have bn : b≠0 := by
      rintro rfl
      rw [zero_pow rp.ne'] at first
      exact Nat.pow_succ_factorization_not_dvd np.ne' hp.out (Nat.modEq_zero_iff_dvd.mp first.symm)
    let D := (r:ℤ_[p])*(b:ℤ_[p])^(r-1)
    have rn : (r:ℤ_[p])≠0 := by exact_mod_cast rp.ne'
    have bp : (b:ℤ_[p])≠0 := by exact_mod_cast bn
    have dn : D≠0 := mul_ne_zero rn (pow_ne_zero _ bp)
    have dv : D.valuation = t := by
      dsimp only [D,t]
      rw [PadicInt.valuation_mul rn (pow_ne_zero _ bp), PadicInt.valuation_pow, valuation_nat,
        valuation_nat,vb]
    have div : (p:ℤ)^k ∣ (b:ℤ)^r-(N:ℤ) := by exact_mod_cast hb.symm.dvd
    have err : ‖(b:ℤ_[p])^r-(N:ℤ_[p])‖ ≤ (p:ℝ)^(-(k:ℤ)) := by
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using
        (PadicInt.norm_int_le_pow_iff_dvd (p:=p)).mpr div
    have close : ‖(b:ℤ_[p])^r-(N:ℤ_[p])‖ < ‖D‖^2 := by
      apply err.trans_lt
      rw [← norm_pow,PadicInt.norm_eq_zpow_neg_valuation (pow_ne_zero 2 dn),PadicInt.valuation_pow,dv]
      apply (zpow_lt_zpow_iff_right₀ (show 1 < (p:ℝ) by exact_mod_cast hp.out.one_lt)).mpr
      exact neg_lt_neg (by exact_mod_cast tk)
    obtain ⟨z,⟨hz,_⟩,_⟩ := BealLayers.PadicMotion.lift_power_layer (b:ℤ_[p]) (N:ℤ_[p]) r close
    exact ⟨z,hz⟩

/-- The valuation-detection digit alone need not lift at a ramified place.
For N=12 and p=r=2 the modulus 8 passes, but the next digit already fails. -/
theorem twelve_dyadic_false_positive :
    (∃ b : ℕ, b^2 ≡ 12 [MOD 8]) ∧ ¬∃ z : ℤ_[2], z^2=12 := by
  refine ⟨⟨2,by decide⟩,?_⟩
  rintro ⟨z,hz⟩
  have e : (PadicInt.toZModPow 4 z)^2 = ((12:ℕ):ZMod (2^4)) := by
    have h : z^2 = ((12:ℕ):ℤ_[2]) := hz
    simpa only [map_pow, map_natCast] using congrArg (PadicInt.toZModPow 4) h
  exact (by decide : ∀ x : ZMod (2^4), x^2 ≠ ((12:ℕ):ZMod (2^4))) _ e

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal
open UniqueFactorizationMonoid

/-- The real conic bound supplies an obstructing prime, with an explicit
precision excluding every local residue, whenever two input marks are known. -/
theorem rough_output_has_bad_prime {A B i j r : ℕ} (ap : 0 < A) (bp : 0 < B)
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hr : 3 ≤ r)
    (rough : 3^3*4^4*(A^i+B^j)^11 ≤ 7^7*(radical (A^i*B^j*(A^i+B^j)))^12) :
    ∃ p ∈ (A^i+B^j).primeFactors, ¬r ∣ (A^i+B^j).factorization p ∧
      ∀ x : ℕ, ¬ x^r ≡ A^i+B^j [MOD p^((A^i+B^j).factorization p+1)] := by
  apply nonpower_has_precision_witness (by positivity)
  rintro ⟨c,hc⟩
  exact (not_lt_of_ge rough) (ConicRadical.marked_ray_radical_strict (pow_pos ap _)
    (pow_pos bp _) rfl hi hj hr rfl rfl hc)

/-- A fixed size cutoff on the testing primes always admits false positives
in every positive real angular interval, even when the exponents are fixed. -/
theorem no_uniform_small_prime_test (T : ℕ) {i j r : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hr : 2 ≤ r) :
    ∃ p k : ℕ, p.Prime ∧ T<p ∧ 0<k ∧ ∀ {u v : ℝ}, 0<u → u<v →
      ∃ A B : ℕ, 0<A ∧ 0<B ∧ A.Coprime B ∧ u<(A:ℝ)^i/(B:ℝ)^j ∧ (A:ℝ)^i/(B:ℝ)^j<v ∧
        (∀ q : ℕ, ∀ _hq : Fact q.Prime, q ≤ T → ∃ z:ℤ_[q], (A:ℤ_[q])^i+(B:ℤ_[q])^j=z^r) ∧
        p∣A^i+B^j ∧ (∀ x : ℕ, ¬x^r ≡ A^i+B^j [MOD p^k]) ∧ ¬∃ c : ℕ, A^i+B^j=c^r := by
  let S := (Finset.range (T+1)).filter Nat.Prime
  have mem (q) : q∈S ↔ q≤T ∧ q.Prime := by simp [S]
  obtain ⟨p,k,prime,out,pk,all⟩ := PadicMotion.dense_rays_with_fixed_missing_prime S hi hj hr
    (fun q h => ((mem q).mp h).2)
  have big : T<p := lt_of_not_ge fun h => out ((mem p).mpr ⟨h,prime⟩)
  refine ⟨p,k,prime,big,pk,?_⟩
  intro u v up uv
  obtain ⟨A,B,pa,pb,co,lo,high,places,divides,obstruction,_,noglobal⟩:=all up uv
  exact ⟨A,B,pa,pb,co,lo,high,fun q fact h => places q ((mem q).mpr ⟨h,fact.out⟩) fact,
    divides,obstruction,noglobal⟩

local instance examplePrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance examplePrimeEightyNine : Fact (Nat.Prime 89) := ⟨by decide⟩

/-- A primitive (3,4,5) ray with genuine local fifth roots at 2, 3 and 7
and a valuation obstruction at the prime 89 dividing its output. -/
theorem example_two_cubed_three_fourth :
    (2:ℕ).Coprime 3 ∧ 2^3+3^4=(89:ℕ) ∧
    (∃ z : ℤ_[2], z^5=89) ∧ (∃ z : ℤ_[3], z^5=89) ∧
    (∃ z : ℤ_[7], z^5=89) ∧ ¬∃ z : ℤ_[89], z^5=89 := by
  have atPlace (p b : ℕ) [Fact p.Prime]
      (x : b^5 ≡ 89 [MOD p^(henselDepth p 89 5)]) : ∃z : ℤ_[p], z^5=89 :=
    (local_root_iff_hensel_depth (N:=89) (r:=5) (by decide) (by decide)).mpr ⟨b,x⟩
  refine ⟨by decide,by decide,atPlace 2 1 (by decide +kernel),atPlace 3 2 (by decide +kernel),
    atPlace 7 3 (by decide +kernel),?_⟩
  rintro ⟨z,h⟩
  have := multiplicity_of_local_root (N:=89) (p:=89) h.symm
  have e : (89:ℕ).factorization 89=1 := by decide +kernel
  omega

/-- Satisfying the coarse conic radical bound leaves an arithmetic problem.
On this primitive ray the sum is 122 squared, and its 61-adic order
excludes every output exponent at least three. -/
theorem low_radical_primitive_nonpower_ray :
    (3:ℕ).Coprime 11 ∧ (3:ℕ)^5+11^4=122^2 ∧
      7^7*(radical ((3:ℕ)^5*11^4*122^2))^12 < 3^3*4^4*(122^2)^11 ∧
      ∀ r : ℕ, 3≤r → ¬∃ c : ℕ, (3:ℕ)^5+11^4=c^r := by
  have rd (a n : ℕ) : radical (a^n) ∣ a := radical_pow_dvd.trans radical_dvd_self
  have d : radical ((3:ℕ)^5*11^4*122^2) ∣ 3*11*122 :=
    radical_mul_dvd.trans (mul_dvd_mul
      (radical_mul_dvd.trans (mul_dvd_mul (rd 3 5) (rd 11 4))) (rd 122 2))
  have bound := Nat.pow_le_pow_left (Nat.le_of_dvd (by decide : 0<3*11*122) d) 12
  refine ⟨by decide,by decide,(Nat.mul_le_mul_left (7^7) bound).trans_lt (by decide +kernel),?_⟩
  intro r hr hc
  have ord := ((power_iff_factorization (r:=r) (N:=3^5+11^4) (by decide)).mp hc)
    61 (Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩)
  have eq : (3^5+11^4 : ℕ).factorization 61 = 2 := by decide +kernel
  rw [eq] at ord
  have small := Nat.le_of_dvd (by decide : 0<2) ord
  omega

end BealLayers.LocalGlobal

/-! Positive primitive sums of odd powers supported on a single output prime. -/

namespace BealLayers.LocalGlobal

private theorem single_support_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
    (x+y)*n < x^n+y^n := by
  have grow : 2*y*n < y^n := by
    induction n, hn using Nat.le_induction with
    | base => nlinarith [Nat.pow_le_pow_left hy 2]
    | succ n h ih =>
      rw [pow_succ]
      have hle : 2*y*(n+1) ≤ 2*y*n*2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*y) (show n+1 ≤ n*2 by omega)
      exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)).trans_le
        (Nat.mul_le_mul_left _ (show 2 ≤ y by omega)))
  have le := Nat.mul_le_mul_right n (show x+y ≤ 2*y by omega)
  omega

private theorem binary_growth {d : ℕ} (hd : 4 ≤ d) : 3*d < 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- With only one output prime the cofactor of U+V divides the odd index d. -/
theorem single_support_cofactor_dvd {U V d p m : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (pp : p.Prime) (eq : U^d+V^d=p^m) :
    ((U^d+V^d)/(U+V)) ∣ d := by
  let Q := (U^d+V^d)/(U+V)
  have lin := od.nat_add_dvd_pow_add_pow U V
  have fac : Q*(U+V)=p^m := (Nat.div_mul_cancel lin).trans eq
  obtain ⟨q,hq,ql⟩ := Nat.exists_prime_and_dvd (show U+V≠1 by omega)
  have same : q=p := (Nat.prime_dvd_prime_iff_eq hq pp).mp <|
    hq.dvd_of_dvd_pow (eq ▸ ql.trans lin)
  have pd : p ∣ U+V := same ▸ ql
  obtain ⟨a,_,qa⟩ := (Nat.dvd_prime_pow pp).mp
    (fac ▸ dvd_mul_right Q (U+V) : Q ∣ p^m)
  have val : Q.factorization p = d.factorization p :=
    odd_quotient_multiplicity up co od pp pd
  rw [qa, pp.factorization_pow,Finsupp.single_eq_same] at val
  change Q∣d
  rw [qa,val]
  exact (pp.pow_dvd_iff_le_factorization od.pos.ne').mpr le_rfl

/-- The single-prime output possibilities are exactly 2 and 9. This
classifies all natural output exponents m, including 1 and 2. -/
theorem odd_sum_prime_power_classification {U V d p m : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (dg : 3≤d) (pp : p.Prime) :
    U^d+V^d = p^m ↔
      (U=1 ∧ V=1 ∧ p=2 ∧ m=1) ∨
      (d=3 ∧ ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)) ∧ p=3 ∧ m=2) := by
  constructor
  · intro eq
    have qd := single_support_cofactor_dvd up vp co od pp eq
    have bound : U^d+V^d ≤ (U+V)*d := by
      have l := Nat.mul_le_mul_right (U+V) (Nat.le_of_dvd od.pos qd)
      rwa [Nat.div_mul_cancel (od.nat_add_dvd_pow_add_pow U V), mul_comm d] at l
    have both : U≤2 ∧ V≤2 := by
      rcases le_total U V with uv|vu
      · have nv : ¬3≤V := fun high => (single_support_growth uv high dg).not_ge bound
        omega
      · have b : V^d+U^d ≤ (V+U)*d := by simpa [add_comm] using bound
        have nu : ¬3≤U := fun high => (single_support_growth vu high dg).not_ge b
        omega
    have finish2 (eq2 : 2=p^m) : p=2 ∧ m=1 := by
      have pd : 2∣p := Nat.prime_two.dvd_of_dvd_pow (show 2∣p^m by rw [←eq2])
      have p2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp pd
      subst p
      exact ⟨rfl, (Nat.pow_right_inj (by decide : 1<2)).mp (by simpa using eq2.symm)⟩
    have finish9 (eq9 : 9=p^m) : p=3 ∧ m=2 := by
      have pd : 3∣p := Nat.prime_three.dvd_of_dvd_pow (show 3∣p^m by rw [←eq9]; decide)
      have p3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp pd
      subst p
      exact ⟨rfl, (Nat.pow_right_inj (by decide : 1<3)).mp (by simpa using eq9.symm)⟩
    have binary (b : 1+2^d≤3*d) : d=3 := by
      by_contra! n
      have := binary_growth (d:=d) (by omega)
      omega
    obtain ⟨ul,vl⟩ := both
    rcases (show U=1 ∨ U=2 by omega) with rfl|rfl <;>
      rcases (show V=1 ∨ V=2 by omega) with rfl|rfl
    · exact Or.inl ⟨rfl,rfl,finish2 (by simpa using eq)⟩
    · have de := binary (by simpa using bound)
      subst d
      exact Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩,finish9 (by simpa using eq)⟩
    · have de := binary (by simpa [add_comm] using bound)
      subst d
      exact Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩,finish9 (by simpa using eq)⟩
    · simp at co
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),rfl,rfl⟩) <;> norm_num

theorem common_odd_prime_power_base_impossible {A B i j d p t r : ℕ}
    (ap : 0<A) (bp : 0<B) (co : A.Coprime B) (od : Odd d) (dg : 3≤d)
    (di : d∣i) (dj : d∣j) (pp : p.Prime) (rg : 3≤r) :
    A^i+B^j ≠ (p^t)^r := by
  intro eq
  have lift : (A^(i/d))^d+(B^(j/d))^d = p^(t*r) := by
    rw [← pow_mul,← pow_mul,Nat.div_mul_cancel di,Nat.div_mul_cancel dj, pow_mul p t r]
    exact eq
  have states := (odd_sum_prime_power_classification (pow_pos ap _) (pow_pos bp _)
    ((co.pow_left _).pow_right _) od dg pp).mp lift
  have tm : t*r=1 ∨ t*r=2 := states.imp (fun h => h.2.2.2) (fun h => h.2.2.2)
  by_cases tz : t=0
  · simp [tz] at tm
  · have lb : r≤t*r := Nat.le_mul_of_pos_left _ (by omega)
    omega

end BealLayers.LocalGlobal

/-! A conditional finite-height reduction. The upper bound on Z in terms of
the radical is an explicit hypothesis throughout. -/

namespace BealLayers.ConicRadical

open UniqueFactorizationMonoid
open BealLayers.LocalGlobal

/-- A pointwise upper inequality for a marked ray forces a strict bound
on its height. No uniform inequality is assumed in this lemma. -/
theorem marked_ray_height_certificate {X Y Z A B C i j r K : ℕ}
    (hx : 0 < X) (hy : 0 < Y) (sum : X+Y=Z) (hi : 3 ≤ i) (hj : 3 ≤ j) (hr : 3 ≤ r)
    (ax : X=A^i) (by_ : Y=B^j) (cz : Z=C^r)
    (upper : Z^23 ≤ K * (radical (X*Y*Z))^24) :
    7^14*Z < K*(3^3*4^4)^2 ∧ Z < K := by
  let R := radical (X*Y*Z)
  have zp : 0 < Z := sum ▸ add_pos hx hy
  have kp : 0 < K := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at upper
    exact (not_le_of_gt (pow_pos zp 23)) upper
  have point : 7^7*R^12 < 3^3*4^4*Z^11 :=
    marked_ray_radical_strict hx hy sum hi hj hr ax by_ cz
  have square : (7^7*R^12)^2 < (3^3*4^4*Z^11)^2 :=
    pow_lt_pow_left₀ point (Nat.zero_le _) (by decide)
  have tight : 7^14*Z < K*(3^3*4^4)^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Z^22)
    calc
      _ = 7^14*Z^23 := by ring
      _ ≤ 7^14*(K*R^24) := Nat.mul_le_mul_left _ upper
      _ = K*(7^7*R^12)^2 := by ring
      _ < K*(3^3*4^4*Z^11)^2 := Nat.mul_lt_mul_of_pos_left square kp
      _ = _ := by ring
  refine ⟨tight,?_⟩
  by_contra! notSmall
  have impossible : K*(3^3*4^4)^2 ≤ 7^14*Z :=
    (Nat.mul_le_mul notSmall (by decide : (3^3*4^4)^2 ≤ (7:ℕ)^14)).trans_eq (Nat.mul_comm _ _)
  exact (not_le_of_gt tight) impossible

/-- Conditional on a uniform radical upper inequality for primitive positive
additive rays, Beal is equivalent to the prime obstruction below height K. -/
theorem beal_iff_height_prime_test {K : ℕ}
    (upper : ∀ X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y → X+Y=Z →
      Z^23 ≤ K * (radical (X*Y*Z))^24) :
    BealConjecture.bealConjecture ↔
      ∀ A B i j r : ℕ, 0 < A → 0 < B → A.Coprime B →
        3 ≤ i → 3 ≤ j → 3 ≤ r → A^i+B^j < K →
        ∃ p ∈ (A^i+B^j).primeFactors, ¬r ∣ (A^i+B^j).factorization p := by
  rw [beal_iff_primitive_prime_obstruction]
  constructor
  · intro all A B i j r ap bp co hi hj hr _
    exact all A B i j r ap bp co hi hj hr
  · intro small A B i j r ap bp co hi hj hr
    by_contra! allgood
    have xp := pow_pos ap i
    have yp := pow_pos bp j
    have support := power_iff_factorization (r:=r) (add_pos xp yp)
    obtain ⟨C,eq⟩ := support.2 allgood
    have bound := marked_ray_height_certificate xp yp rfl hi hj hr rfl rfl eq
      (upper _ _ _ xp yp (co.pow i j) rfl)
    obtain ⟨p,hp,bad⟩ := small A B i j r ap bp co hi hj hr bound.2
    exact bad (allgood p hp)

private theorem index_lt_pow {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : n < a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have growth := Nat.mul_le_mul_left (a^n) ha
    rw [pow_succ]
    omega

/-- With the same uniform premise all five search indices may also be
bounded by K. This yields a genuinely finite test even at unit input bases. -/
theorem beal_iff_finite_prime_test {K : ℕ}
    (upper : ∀ X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y → X+Y=Z →
      Z^23 ≤ K * (radical (X*Y*Z))^24) :
    BealConjecture.bealConjecture ↔
      ∀ A B i j r : ℕ, A < K → B < K → i < K → j < K → r < K →
        0 < A → 0 < B → A.Coprime B → 3 ≤ i → 3 ≤ j → 3 ≤ r → A^i+B^j < K →
        ∃ p ∈ (A^i+B^j).primeFactors, ¬r ∣ (A^i+B^j).factorization p := by
  rw [beal_iff_height_prime_test upper]
  constructor
  · intro all A B i j r _ _ _ _ _ ap bp co hi hj hr hK
    exact all A B i j r ap bp co hi hj hr hK
  · intro finiteTest A B i j r ap bp co hi hj hr hK
    classical
    by_contra! allgood
    let N := A^i+B^j
    have xp := pow_pos ap i
    have yp := pow_pos bp j
    obtain ⟨C,eq⟩ := (power_iff_factorization (r:=r) (add_pos xp yp)).2 allgood
    have cLarge : 2 ≤ C := by
      by_contra! h
      have tiny := Nat.pow_le_pow_left (by omega : C ≤ 1) r
      rw [one_pow,←eq] at tiny
      omega
    have rK : r < K := (index_lt_pow cLarge r).trans (eq ▸ hK)
    have shorten {a n : ℕ} (positive : 0<a) (large : 3 ≤ n) (size : a^n ≤ N) :
        ∃ k : ℕ, 3 ≤ k ∧ k < K ∧ a^k=a^n := by
      by_cases unit : a=1
      · exact ⟨r,hr,rK,by simp [unit]⟩
      · exact ⟨n,large,(index_lt_pow (by omega : 2 ≤ a) n).trans ((size.trans_lt hK)),rfl⟩
    have base_bound {a n : ℕ} (positive : 0 < a) (large : 3 ≤ n) (size : a^n ≤ N) : a < K := by
      have t := Nat.pow_le_pow_right positive (by omega : 1 ≤ n)
      rw [pow_one] at t
      exact (t.trans size).trans_lt hK
    have xs : A^i ≤ N := Nat.le_add_right _ _
    have ys : B^j ≤ N := Nat.le_add_left _ _
    obtain ⟨u,ul,uk,eu⟩ := shorten ap hi xs
    obtain ⟨v,vl,vk,ev⟩ := shorten bp hj ys
    obtain ⟨p,hp,bad⟩ := finiteTest A B u v r (base_bound ap hi xs) (base_bound bp hj ys)
      uk vk rK ap bp co ul vl hr (by simpa only [eu,ev] using hK)
    rw [eu,ev] at hp bad
    exact bad (allgood p hp)

end BealLayers.ConicRadical
