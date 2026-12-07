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

namespace BealLayers.LocalGlobal

private theorem index_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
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

/-- When the odd-power quotient exceeds the index, it introduces a new prime. -/
theorem odd_layer_support_strict {x y b : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (ob : Odd b) (growth : (x+y)*b < x^b+y^b) :
    (x+y).primeFactors ⊂ (x^b+y^b).primeFactors := by
  let Q := (x^b+y^b)/(x+y)
  have dv := ob.nat_add_dvd_pow_add_pow x y
  have np : 0<x^b+y^b := by positivity
  have qp : 0<Q := Nat.div_pos (Nat.le_of_dvd np dv) (by omega)
  have fac : Q*(x+y)=x^b+y^b := Nat.div_mul_cancel dv
  apply lt_of_le_of_ne (Nat.primeFactors_mono dv np.ne')
  intro same
  have qd : Q∣b := (Nat.factorization_le_iff_dvd qp.ne' ob.pos.ne').mp (by
    intro p
    by_cases pd : p∈Q.primeFactors
    · have pp:=Nat.prime_of_mem_primeFactors pd
      have pn : p∣x^b+y^b := fac ▸ (Nat.dvd_of_mem_primeFactors pd).trans (dvd_mul_right Q _)
      have pl : p∣x+y := Nat.dvd_of_mem_primeFactors (same ▸ pp.mem_primeFactors pn np.ne')
      exact (odd_quotient_multiplicity xp co ob pp pl).le
    · have zero : Q.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using pd)
      simp [zero])
  have le := Nat.mul_le_mul_right (x+y) (Nat.le_of_dvd ob.pos qd)
  rw [fac,mul_comm b] at le
  exact growth.not_ge le

private theorem high_power_excludes_simple_prime {n C r p : ℕ}
    (eq : n=C^r) (rg : 3≤r) (simple : n.factorization p=1) : False := by
  have h : r ∣ n.factorization p := by
    rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right r _
  rw [simple] at h
  have := Nat.le_of_dvd (by decide : 0<1) h
  omega

private theorem two_prime_inner_index {U V C a b r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (oa : Odd a) (ob : Odd b) (ag : 3≤a) (bg : 3≤b) (rg : 3≤r)
    (eq : U^(a*b)+V^(a*b)=C^r) (small : C.primeFactors.card≤2) :
    a=3 ∧ ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)) := by
  have nontriv : 2≤U ∨ 2≤V := by
    by_contra! h
    have hu : U=1 := by omega
    have hv : V=1 := by omega
    apply high_power_excludes_simple_prime (n:=2) (p:=2) (by simpa [hu,hv] using eq) rg
    exact Nat.prime_two.factorization_self
  have lift {w : ℕ} (hw : 2≤w) : 3≤w^a := by
    calc
      3 ≤ 2^3 := by decide
      _ ≤ w^3 := Nat.pow_le_pow_left hw _
      _ ≤ w^a := Nat.pow_le_pow_right (by omega) ag
  have big := nontriv.imp (@lift U) (@lift V)
  have growth : (U^a+V^a)*b < (U^a)^b+(V^a)^b := by
    rcases le_total (U^a) (V^a) with uv|vu
    · exact index_growth uv (by omega) bg
    · simpa [add_comm] using index_growth vu (by omega) bg
  have strict := Finset.card_lt_card <| odd_layer_support_strict (pow_pos up _) (pow_pos vp _)
    ((co.pow_left _).pow_right _) ob growth
  rw [←pow_mul,←pow_mul,eq,Nat.primeFactors_pow C (by omega)] at strict
  let N := U^a+V^a
  have np : 1<N := by
    have := pow_pos up a
    have := pow_pos vp a
    dsimp [N]
    omega
  have cnt : N.primeFactors.card≤1 := by dsimp [N]; omega
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show N≠1 by omega)
  have mem := pp.mem_primeFactors pd (by omega : N≠0)
  have singleton : N.primeFactors={p} := by
    ext j
    simp only [Finset.mem_singleton]
    exact ⟨fun hj => (Finset.card_le_one.mp cnt) j hj p mem, fun e => e ▸ mem⟩
  have exp := Nat.prod_primeFactors_pow_factorization (by omega : N≠0)
  rw [singleton,Finset.prod_singleton] at exp
  rcases (odd_sum_prime_power_classification up vp co oa ag pp).mp exp with h|h
  · obtain ⟨u,v,_⟩:=h
    omega
  · exact ⟨h.1,h.2.1⟩

/-- At most two primes in the output force the common odd index to be prime. -/
theorem two_prime_output_odd_index_prime {U V C d r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (dg : 3≤d) (rg : 3≤r)
    (eq : U^d+V^d=C^r) (small : C.primeFactors.card≤2) : d.Prime := by
  by_contra h
  obtain ⟨a,b,al,bl,ab⟩:= (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤d)).mp h
  have odds := Nat.odd_mul.mp (ab ▸ od : Odd (a*b))
  have sizes {z w : ℕ} (oz : Odd z) (wl : w<d) (zw : z*w=d) : 3≤z := by
    obtain ⟨k,hk⟩:=oz
    have h1 : z≠1 := by
      rintro rfl
      rw [one_mul] at zw
      omega
    omega
  have ag := sizes odds.1 bl ab
  have bg := sizes odds.2 al ((Nat.mul_comm b a).trans ab)
  have eq' : U^(a*b)+V^(a*b)=C^r := by rwa [ab]
  have s := two_prime_inner_index up vp co odds.1 odds.2 ag bg rg eq' small
  have t := two_prime_inner_index up vp co odds.2 odds.1 bg ag rg
    (by simpa [Nat.mul_comm b a] using eq') small
  obtain ⟨rfl,inputs⟩ := s
  obtain ⟨rfl,_⟩ := t
  have eq513 : 513=C^r := by
    rcases inputs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at eq' <;> exact eq'
  apply high_power_excludes_simple_prime (p:=19) eq513 rg
  rw [show 513=27*19 by decide,Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬19∣27),
    (show Nat.Prime 19 by decide).factorization_self]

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

/-! Two arithmetic lemmas from the accepted Left to Solve reduction
lefttosolve2/open-math-agents, reductions/BealConjecture.beal_conjecture.R3.lean.
Their proofs are reproduced so the standalone bundle can be built with Mathlib. -/

namespace BealLayers.LocalGlobal.OddPrimeFacts

/-- For an odd exponent the 2-part of the sum is the 2-part of the linear factor. -/
private theorem twoVal_sum {u v n : ℕ} (hn : Odd n) (hu : 0 < u)
    (he : 2 ∣ u + v) (hnu : ¬ 2 ∣ u) :
    padicValNat 2 (u ^ n + v ^ n) = padicValNat 2 (u + v) := by
  have he' : (2 : ℤ) ∣ (u : ℤ) - -(v : ℤ) := by
    rw [sub_neg_eq_add]
    exact_mod_cast he
  have hnu' : ¬ (2 : ℤ) ∣ (u : ℤ) := by exact_mod_cast hnu
  have hnn' : ¬ (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn.not_two_dvd_nat
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two he' hnu' hnn'
  rw [hn.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at h
  apply Nat.cast_injective (R := ℕ∞)
  rw [padicValNat_eq_emultiplicity (by positivity), padicValNat_eq_emultiplicity (by omega),
    ← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
  push_cast
  exact h

/-- If the sum of powers has no prime outside the support of the linear factor,
it divides the linear factor times the exponent. -/
theorem sum_dvd_of_no_new_prime {u v n : ℕ} (hu : 0 < u) (hc : u.Coprime v)
    (hn : Odd n) (hs : ∀ q : ℕ, q.Prime → q ∣ u ^ n + v ^ n → q ∣ u + v) :
    u ^ n + v ^ n ∣ (u + v) * n := by
  have hn0 := hn.pos
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
  intro q hq
  by_cases hdiv : q ∣ u ^ n + v ^ n
  · have hsum := hs q hq hdiv
    have hqu : ¬ q ∣ u := by
      intro h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, h, (Nat.dvd_add_iff_right h).mpr hsum⟩) hc
    let : Fact q.Prime := ⟨hq⟩
    rw [Nat.factorization_mul (by omega) hn0.ne', Finsupp.add_apply]
    simp only [Nat.factorization_def _ hq]
    rcases hq.eq_two_or_odd with rfl | ho
    · rw [twoVal_sum hn hu hsum hqu]
      omega
    · exact (padicValNat.pow_add_pow (Nat.odd_iff.mpr ho) hsum hqu hn).le
  · simp [Nat.factorization_eq_zero_of_not_dvd hdiv]

/-- Once the larger base has passed the initial threshold, exponential growth
preserves the strict inequality for every subsequent exponent. -/
private theorem grow {u v n k : ℕ} (huv : u ≤ v) (hv : 2 ≤ v) (hk : 1 ≤ k)
    (hstart : 2 * v * k < v ^ k) (hkn : k ≤ n) :
    (u + v) * n < u ^ n + v ^ n := by
  have step : 2 * v * n < v ^ n := by
    induction n, hkn using Nat.le_induction with
    | base => exact hstart
    | succ m hkm ih =>
      rw [pow_succ]
      have h1 : 2 * v * (m+1) ≤ 2 * v * m * 2 := by
        have hm : m + 1 ≤ m * 2 := by omega
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*v) hm
      calc
        _ ≤ _ := h1
        _ < v ^ m * 2 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hv
  have hsmall := Nat.mul_le_mul_right n (show u + v ≤ 2*v by omega)
  omega

private theorem two_or_nine_ne_high_power {c z : ℕ} (hz : 2 < z) :
    c ^ z ≠ 2 ∧ c ^ z ≠ 9 := by
  rcases lt_or_ge c 3 with hc | hc
  · interval_cases c
    · simp [Nat.ne_of_gt (show 0 < z by omega)]
    · simp
    · rcases eq_or_lt_of_le (show 3 ≤ z by omega) with rfl | h
      · decide
      · have h16 : 16 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ z by omega)
        omega
  · have h27 : 27 ≤ c ^ z := (Nat.pow_le_pow_left hc 3).trans
          (Nat.pow_le_pow_right (by omega) (show 3 ≤ z by omega))
    omega

private theorem new_prime_ordered {u v c n z : ℕ} (hu : 0 < u) (huv : u ≤ v)
    (hc : u.Coprime v) (hn : Odd n) (hn3 : 3 ≤ n) (hz : 2 < z)
    (he : u ^ n + v ^ n = c ^ z) :
    ∃ q : ℕ, q.Prime ∧ q ∣ c ∧ ¬ q ∣ u + v := by
  by_contra! h
  have hs := sum_dvd_of_no_new_prime hu hc hn (by
    intro q hq hd
    exact h q hq (hq.dvd_of_dvd_pow (he ▸ hd)))
  have hn0 := hn.pos
  have bound := Nat.le_of_dvd (by positivity) hs
  by_cases h3 : 3 ≤ v
  · have hstart : 2 * v * 3 < v ^ 3 := by nlinarith [Nat.pow_le_pow_left h3 2]
    exact (not_lt_of_ge bound) (grow huv (by omega) (by decide) hstart hn3)
  by_cases h1 : v = 1
  · have hu1 : u = 1 := by omega
    simp [h1, hu1] at he
    exact (two_or_nine_ne_high_power hz).1 he.symm
  have hv2 : v = 2 := by omega
  subst v
  have hu1 : u = 1 := by
    interval_cases u <;> simp_all
  subst u
  by_cases h5 : 5 ≤ n
  · exact (not_lt_of_ge bound) (grow (by decide : 1 ≤ 2) (by decide) (by decide : 1 ≤ 5) (by decide) h5)
  have hn' : n = 3 := by have := Nat.odd_iff.mp hn; omega
  subst n
  exact (two_or_nine_ne_high_power hz).2 he.symm

theorem exists_new_prime {u v c n z : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) (hn : Odd n) (hn3 : 3 ≤ n) (hz : 2 < z)
    (he : u ^ n + v ^ n = c ^ z) :
    ∃ q : ℕ, q.Prime ∧ q ∣ c ∧ ¬ q ∣ u + v := by
  rcases le_total u v with h | h
  · exact new_prime_ordered hu h hc hn hn3 hz he
  · simpa only [add_comm v u] using
      new_prime_ordered hv h hc.symm hn hn3 hz (he := (add_comm ..).trans he)

/-- At a new prime the ratio of the signed bases has the full prime-power order. -/
theorem new_prime_congruence {u v p q k : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (hc : u.Coprime v) (hs : q ∣ u ^ (p ^ (k+1)) + v ^ (p ^ (k+1)))
    (hns : ¬ q ∣ u ^ (p ^ k) + v ^ (p ^ k)) :
    2 * p ^ (k+1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hsum : (u : ZMod q) ^ (p ^ (k+1)) + (v : ZMod q) ^ (p ^ (k+1)) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hs
  have hnot : (u : ZMod q) ^ (p ^ k) + (v : ZMod q) ^ (p ^ k) ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using mt (ZMod.natCast_eq_zero_iff _ _).mp hns
  have hv : (v : ZMod q) ≠ 0 := by
    intro hv
    have hu : (u : ZMod q) ^ (p ^ (k+1)) = 0 := by simpa [hv, hp.ne_zero] using hsum
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq,
      (ZMod.natCast_eq_zero_iff _ _).1 (by by_contra h; exact pow_ne_zero _ h hu), (ZMod.natCast_eq_zero_iff _ _).1 hv⟩) hc
  have hu : (u : ZMod q) ≠ 0 := by
    intro hu
    simp [hu, hp.ne_zero, pow_ne_zero _ hv] at hsum
  let t := -(u : ZMod q) / (v : ZMod q)
  have hratio (j : ℕ) : t ^ (p ^ j) = 1 ↔
      (u : ZMod q) ^ (p ^ j) + (v : ZMod q) ^ (p ^ j) = 0 := by
    rw [show t = _ from rfl, div_pow, (ho.pow).neg_pow, div_eq_iff (pow_ne_zero _ hv), one_mul]
    constructor <;> intro h <;> linear_combination -h
  have horder : orderOf t = p ^ (k+1) :=
    orderOf_eq_prime_pow (mt (hratio k).mp hnot) ((hratio (k+1)).mpr hsum)
  have hd : p ^ (k+1) ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero (neg_ne_zero.mpr hu) hv)
  have hpdiv : p ∣ q - 1 := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hd
  have hq2 : q ≠ 2 := by
    intro e
    simp [e, hp.not_dvd_one] at hpdiv
  have hqo := hq.eq_two_or_odd.resolve_left hq2
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (ho.pow.not_two_dvd_nat)).mul_dvd_of_dvd_of_dvd
    (by omega) hd

end BealLayers.LocalGlobal.OddPrimeFacts

namespace BealLayers.LocalGlobal

/-- With exactly two prime divisors of the output, one supplies the linear
factor and the other supplies the cyclotomic factor, up to their common
divisor with the index. The latter prime is 1 modulo twice the index. -/
theorem two_prime_odd_layer {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d + V^d = C^r) (card : C.primeFactors.card = 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < a ∧ 0 < b ∧ C = p^a * q^b ∧
      (U+V) * (U+V).gcd d = p^(r*a) ∧
      (U^d+V^d)/(U+V) = (U+V).gcd d * q^(r*b) ∧ 2*d ∣ q-1 := by
  have cp : 0 < C := by
    by_contra! hz
    have z : C = 0 := by omega
    simp [z] at card
  obtain ⟨q, qq, qc, qn⟩ := OddPrimeFacts.exists_new_prime up vp co od dg (by omega) eq
  obtain ⟨p, pp, pl⟩ := Nat.exists_prime_and_dvd (show U+V ≠ 1 by omega)
  have lifts {s : ℕ} (sp : s.Prime) (sl : s ∣ U+V) : s ∣ C :=
    sp.dvd_of_dvd_pow (eq ▸ sl.trans (od.nat_add_dvd_pow_add_pow U V) : s ∣ C^r)
  have pc := lifts pp pl
  have pq : p ≠ q := fun h => qn (h ▸ pl)
  have pc' := pp.mem_primeFactors pc cp.ne'
  have qc' := qq.mem_primeFactors qc cp.ne'
  have sc : C.primeFactors = {p,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      rcases Finset.mem_insert.mp hs with h | h
      · simpa [h] using pc'
      · simpa [Finset.mem_singleton.mp h] using qc'
    · simp [pq, card]
  have sl : (U+V).primeFactors = {p} := by
    ext s
    constructor
    · intro hs
      have sp := Nat.prime_of_mem_primeFactors hs
      have sd := Nat.dvd_of_mem_primeFactors hs
      have sm := sp.mem_primeFactors (lifts sp sd) cp.ne'
      rw [sc, Finset.mem_insert, Finset.mem_singleton] at sm
      rcases sm with rfl | rfl
      · simp
      · exact (qn sd).elim
    · intro hs
      obtain rfl := Finset.mem_singleton.mp hs
      exact pp.mem_primeFactors pl (by omega)
  let a := C.factorization p
  let b := C.factorization q
  have ap : 0 < a := (pp.dvd_iff_one_le_factorization cp.ne').mp pc
  have bp : 0 < b := (qq.dvd_iff_one_le_factorization cp.ne').mp qc
  have facC : C = p^a * q^b := by
    simpa [sc, pq, a, b] using Nat.prod_primeFactors_pow_factorization cp.ne'
  have mark : primePart (U+V).primeFactors d = (U+V).gcd d := by
    by_cases e : p = d
    · subst d
      simp [primePart, sl, pp.factorization_self, Nat.gcd_eq_right pl]
    · have npd : ¬ p ∣ d := fun h => e ((Nat.prime_dvd_prime_iff_eq pp dp).mp h)
      have ndl : ¬ d ∣ U+V := by
        intro h
        have hh := dp.mem_primeFactors h (show U+V ≠ 0 by omega)
        rw [sl] at hh
        exact e (Finset.mem_singleton.mp hh).symm
      have gg := (dp.coprime_iff_not_dvd.mpr ndl).symm.gcd_eq_one
      simp [primePart, sl, gg, Nat.factorization_eq_zero_of_not_dvd npd]
  have root : primePart (U+V).primeFactors C = p^a := by simp [primePart, sl, a]
  have lw := (odd_linear_twisted_power up co od cp eq).1
  rw [mark, root, ← pow_mul, mul_comm a r] at lw
  have prodEq : U^d+V^d = (U+V) * ((U+V).gcd d * q^(r*b)) := calc
    _ = C^r := eq
    _ = p^(r*a) * q^(r*b) := by
      nth_rw 1 [facC]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a r, mul_comm b r]
    _ = _ := by rw [← lw, mul_assoc]
  have qu : (U^d+V^d)/(U+V) = (U+V).gcd d * q^(r*b) := by
    rw [prodEq, Nat.mul_div_cancel_left _ (show 0 < U+V by omega)]
  have qsum : q ∣ U^d+V^d := eq.symm ▸ (dvd_pow qc (by omega : r ≠ 0))
  have qm := OddPrimeFacts.new_prime_congruence (k := 0) dp od qq co
    (by simpa using qsum) (by simpa using qn)
  exact ⟨p, q, a, b, pp, qq, pq, ap, bp, facC, lw, qu, by simpa using qm⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem tower_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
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

/-- Each successive odd index at least three adds a previously absent prime. -/
theorem odd_tower_support_lower_bound {x y : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (large : 3≤x ∨ 3≤y) (F : List ℕ)
    (indices : ∀p∈F, Odd p ∧ 3≤p) :
    (x+y).primeFactors.card + F.length ≤ (x^F.prod+y^F.prod).primeFactors.card := by
  induction F generalizing x y with
  | nil => simp
  | cons p F ih =>
    obtain ⟨op,pg⟩:=indices p (.head _)
    have growth : (x+y)*p < x^p+y^p := by
      rcases le_total x y with xy|yx
      · exact tower_growth xy (by omega) pg
      · simpa [add_comm] using tower_growth yx (by omega) pg
    have step := Finset.card_lt_card (odd_layer_support_strict xp yp co op growth)
    have lift {w : ℕ} (hw : 3≤w) : 3≤w^p := by
      calc 3 ≤ w^1 := by simpa
           _ ≤ w^p := Nat.pow_le_pow_right (by omega) (by omega)
    have rest := ih (pow_pos xp p) (pow_pos yp p) ((co.pow_left p).pow_right p)
      (large.imp (@lift x) (@lift y)) (fun q hq => indices q (.tail _ hq))
    simp only [List.prod_cons,pow_mul,List.length_cons]
    omega

/-- Ω(d) counts prime factors with multiplicity. -/
theorem odd_index_support_lower_bound {x y d : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (large : 3≤x ∨ 3≤y) (od : Odd d) :
    (x+y).primeFactors.card + d.primeFactorsList.length ≤ (x^d+y^d).primeFactors.card := by
  have indices (p : ℕ) (hp : p∈d.primeFactorsList) : Odd p ∧ 3≤p := by
    have pp:=Nat.prime_of_mem_primeFactorsList hp
    have pd:=Nat.dvd_of_mem_primeFactorsList hp
    have ne : p≠2 := by rintro rfl; exact od.not_two_dvd_nat pd
    exact ⟨pp.odd_of_ne_two ne,by have := pp.two_le; omega⟩
  simpa [Nat.prod_primeFactorsList od.pos.ne'] using
    odd_tower_support_lower_bound xp yp co large d.primeFactorsList indices

private theorem tower_power_dvd {N C r : ℕ} (eq : N=C^r) (p : ℕ) :
    r∣N.factorization p := by
  rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right r _

private theorem binary_ternary_tower_impossible {C r : ℕ} (rg : 3≤r) (k : ℕ) :
    1+2^(3^k) ≠ C^r := by
  intro eq
  have no (s : ℕ) (pos : 0<s) (small : s<r) (dv : r∣s) : False := by
    have := Nat.le_of_dvd pos dv
    omega
  cases k with
  | zero =>
    have ord := tower_power_dvd eq 3
    change r∣(3:ℕ).factorization 3 at ord
    rw [Nat.prime_three.factorization_self] at ord
    exact no 1 (by decide) (by omega) ord
  | succ k =>
    cases k with
    | zero =>
      have ord := tower_power_dvd eq 3
      change r∣((3:ℕ)^2).factorization 3 at ord
      rw [Nat.prime_three.factorization_pow,Finsupp.single_eq_same] at ord
      exact no 2 (by decide) (by omega) ord
    | succ k =>
      have p19 : Nat.Prime 19 := by decide
      have v19 : (1+512 : ℕ).factorization 19 = 1 := by
        rw [show (1+512:ℕ)=27*19 by decide,Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬19∣27),
          p19.factorization_self]
      have clean : ¬19∣3^k := fun h => (by decide : ¬19∣3) (p19.dvd_of_dvd_pow h)
      have val := odd_linear_multiplicity (U:=1) (V:=512) (by decide) (by simp)
        ((by decide : Odd 3).pow (n:=k)) p19 (by decide)
      rw [v19,Nat.factorization_eq_zero_of_not_dvd clean,add_zero,one_pow] at val
      have ex : 3^(k+1+1) = 9*3^k := by rw [pow_succ,pow_succ]; ring
      rw [ex,pow_mul] at eq
      have ord := tower_power_dvd eq 19
      change r∣(1+512^(3^k)).factorization 19 at ord
      exact no 1 (by decide) (by omega) (val ▸ ord)

private theorem binary_has_large_index {d C r : ℕ} (od : Odd d) (dg : 3≤d) (rg : 3≤r)
    (eq : 1+2^d=C^r) : ∃p, p.Prime ∧ p∣d ∧ 5≤p := by
  by_contra! h
  have unique {p : ℕ} (pp : p.Prime) (pd : p∣d) : p=3 := by
    have low := h p pp pd
    have evenFree : p≠2 := by rintro rfl; exact od.not_two_dvd_nat pd
    have four : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pp
    have := pp.two_le
    omega
  obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd (by omega : d≠1)
  have p3 := unique pp pd
  have sing : d.primeFactors={3} := by
    ext q
    simp only [Finset.mem_singleton]
    exact ⟨fun m => unique (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m),
      fun e => e ▸ p3 ▸ pp.mem_primeFactors pd od.pos.ne'⟩
  have tern := Nat.prod_primeFactors_pow_factorization od.pos.ne'
  rw [sing,Finset.prod_singleton] at tern
  exact binary_ternary_tower_impossible rg (d.factorization 3) (tern ▸ eq)

private theorem binary_index_support {d C r : ℕ} (od : Odd d) (dg : 3≤d) (rg : 3≤r)
    (eq : 1+2^d=C^r) :
    (1+2:ℕ).primeFactors.card+d.primeFactorsList.length≤C.primeFactors.card := by
  obtain ⟨p,pp,⟨k,dk⟩,pl⟩:=binary_has_large_index od dg rg eq
  have odds := Nat.odd_mul.mp (dk ▸ od : Odd (p*k))
  have bg {i : ℕ} (gi : 4 ≤ i) : 3*i < 2^i := by
    induction i, gi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have growth : (1+2)*p < 1^p+2^p := by
    have := bg (i:=p) (by omega)
    simp only [one_pow]
    omega
  have step := Finset.card_lt_card <| odd_layer_support_strict (by decide : 0<1)
    (by decide : 0<2) (by simp) odds.1 growth
  have big : 3≤2^p := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤p by omega)
    omega
  have rest := odd_index_support_lower_bound (by decide : 0<1) (pow_pos (by decide : 0<2) p)
    (by simp) (Or.inr big) odds.2
  have counts := (Nat.perm_primeFactorsList_mul pp.ne_zero odds.2.pos.ne').length_eq
  rw [Nat.primeFactorsList_prime pp,List.length_append,List.length_singleton] at counts
  rw [one_pow] at step
  rw [one_pow,←pow_mul,←dk,eq,Nat.primeFactors_pow C (by omega)] at rest
  rw [dk]
  omega

/-- In a primitive perfect power, every odd common-index factor counted
with multiplicity requires its own additional distinct output prime. -/
theorem perfect_power_odd_index_support {x y C d r : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (od : Odd d) (dg : 3≤d) (rg : 3≤r) (eq : x^d+y^d=C^r) :
    (x+y).primeFactors.card + d.primeFactorsList.length ≤ C.primeFactors.card := by
  by_cases big : 3≤x ∨ 3≤y
  · have b := odd_index_support_lower_bound xp yp co big od
    rwa [eq,Nat.primeFactors_pow C (by omega)] at b
  · push Not at big
    rcases (show x=1 ∨ x=2 by omega) with rfl|rfl <;>
      rcases (show y=1 ∨ y=2 by omega) with rfl|rfl
    · have ord := tower_power_dvd (show 2=C^r by simpa using eq) 2
      rw [Nat.prime_two.factorization_self] at ord
      have := Nat.le_of_dvd (by decide : 0<1) ord
      omega
    · exact binary_index_support od dg rg (by simpa using eq)
    · exact binary_index_support od dg rg (by simpa [add_comm] using eq)
    · simp at co

end BealLayers.LocalGlobal

namespace BealLayers.CommonOrders
open Finset

def chordFactor (a b:ℤ) (p:ℕ) := ∑ i ∈ range p, a^i*b^(p-1-i)

theorem chord_factorization (a b:ℤ) (p:ℕ) :
    chordFactor a b p*(a-b)=a^p-b^p := geom_sum₂_mul a b p

private theorem prime_chord_factor {a b:ℤ} {p:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime a b) (big:p<(chordFactor a b p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣chordFactor a b p ∧ ¬(q:ℤ)∣a-b := by
  let F := chordFactor a b p
  have unitA {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) : ¬(q:ℤ)∣a := by
    intro da
    have db : (q:ℤ)∣b := (dvd_sub_right da).mp d
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime da db)
  have only {q:ℕ} (qq:q.Prime) (d:(q:ℤ)∣a-b) (f:(q:ℤ)∣F) : q=p := by
    by_contra ne
    have np : ¬(q:ℤ)∣(p:ℤ) := by exact_mod_cast (fun (h:q∣p) => ne ((Nat.prime_dvd_prime_iff_eq qq pP).mp h))
    exact not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp qq) d (unitA qq d) np f
  by_contra! fail
  have linear {q:ℕ} (qq:q.Prime) (d:q∣F.natAbs) : (q:ℤ)∣a-b :=
    fail q qq (Int.natAbs_dvd_natAbs.mp (by simpa using d))
  obtain ⟨q,qq,dq⟩ := Nat.exists_prime_and_dvd (show F.natAbs≠1 by have := pP.one_lt; change p<F.natAbs at big; omega)
  have dqp := only qq (linear qq dq) (Int.natAbs_dvd_natAbs.mp (by simpa using dq))
  subst q
  have dib := linear qq dq
  obtain ⟨k,ek⟩ := dq
  have loop : k≠1 := by intro one; rw [one,mul_one] at ek; exact (Nat.ne_of_lt big) ek.symm
  obtain ⟨r,rr,dr⟩ := Nat.exists_prime_and_dvd loop
  have rad : r∣F.natAbs := ek ▸ dvd_mul_of_dvd_right dr _
  have rs := only rr (linear rr rad) (Int.natAbs_dvd_natAbs.mp (by simpa using rad))
  subst r
  have f2 : (p:ℤ)^2∣F := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_pow,Int.natAbs_natCast,ek,pow_two]
    exact Nat.mul_dvd_mul_left p dr)
  obtain ⟨l,el⟩ := dib
  have ab : a=b+p*l := by linarith
  have e := odd_sq_dvd_geom_sum₂_sub b l po
  rw [←ab] at e
  have fp : (p:ℤ)^2∣(p:ℤ)*b^(p-1) := (dvd_sub_right f2).mp e
  rw [sq] at fp
  have pb := (Nat.prime_iff_prime_int.mp pP).dvd_of_dvd_pow
    ((mul_dvd_mul_iff_left (by exact_mod_cast pP.ne_zero : (p:ℤ)≠0)).mp fp)
  exact unitA pP ⟨l,el⟩ (ab ▸ dvd_add pb (dvd_mul_right ..))

theorem primitive_order_from_factor {x y:ℤ} {p k:ℕ} (pP:p.Prime) (po:Odd p)
    (co:IsCoprime x y) (big:p<(chordFactor (x^(p^k)) (y^(p^k)) p).natAbs) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) ∧
      ¬(q:ℤ)∣y ∧ orderOf ((x:ZMod q)*(y:ZMod q)⁻¹)=p^(k+1) ∧ 2*p^(k+1)∣q-1 := by
  let a:=x^(p^k)
  let b:=y^(p^k)
  obtain ⟨q,qq,f,nz⟩ := prime_chord_factor pP po ((co.pow_left (m:=p^k)).pow_right (n:=p^k)) big
  letI : Fact q.Prime := ⟨qq⟩
  letI : Fact p.Prime := ⟨pP⟩
  have e : (q:ℤ)∣a^p-b^p := (chord_factorization a b p) ▸ dvd_mul_of_dvd_left f _
  have eq : (q:ℤ)∣x^(p^(k+1))-y^(p^(k+1)) := by simpa [a,b,pow_succ p k,pow_mul] using e
  have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr eq
  push_cast at red
  have no : ¬(q:ℤ)∣y := by
    intro d
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    rw [zz,zero_pow (pow_ne_zero _ pP.ne_zero),sub_zero] at red
    have xd : (q:ℤ)∣x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero red)
    exact (Nat.prime_iff_prime_int.mp qq).not_unit (co.isRelPrime xd d)
  have ny : (y:ZMod q)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp no
  let r := (x:ZMod q)/(y:ZMod q)
  have fin : r^(p^(k+1))=1 := (div_pow ..).trans ((div_eq_one_iff_eq (pow_ne_zero _ ny)).mpr (sub_eq_zero.mp red))
  have non : r^(p^k)≠1 := by
    intro h
    have same := (div_eq_one_iff_eq (pow_ne_zero _ ny)).mp ((div_pow ..).symm.trans h)
    apply nz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr same
  have order := orderOf_eq_prime_pow non fin
  have rn : r≠0 := by intro z; rw [z,zero_pow (pow_ne_zero _ pP.ne_zero)] at fin; exact zero_ne_one fin
  have dv : p^(k+1)∣q-1 := order ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one rn)
  have q2 : q≠2 := by rintro rfl; have h := Nat.dvd_one.mp dv; simp [pP.ne_one,Nat.succ_ne_zero] at h
  have tq : 2∣q-1 := by obtain ⟨j,hj⟩ := qq.odd_of_ne_two q2; exact ⟨j,by omega⟩
  exact ⟨q,qq,eq,no,by simpa only [r,div_eq_mul_inv] using order,
    ((Nat.prime_two.coprime_iff_not_dvd.mpr po.not_two_dvd_nat).pow_right _).mul_dvd_of_dvd_of_dvd tq dv⟩

private theorem large_index {a p:ℕ} (ha:2≤a) (p5:5≤p) : 2*p<a^(p-1) := by
  have bound (k:ℕ) : 2*(k+5)<2^(k+4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+4=(k+4)+1 by omega,pow_succ]
      omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p5
  have h := bound k
  rw [show 5+k-1=k+4 by omega]
  exact (by simpa [add_comm] using h : 2*(5+k)<2^(k+4)).trans_le (Nat.pow_le_pow_left ha _)

theorem large_signed_factors {a b p:ℕ} (bpos:0<b) (ab:b<a) (p5:5≤p) (po:Odd p) :
    p<(chordFactor a b p).natAbs ∧ p<(chordFactor a (-(b:ℤ)) p).natAbs := by
  have a2 : 2≤a := by omega
  have ib := large_index a2 p5
  have bp : b^(p-1)≤a^(p-1) := Nat.pow_le_pow_left ab.le _
  have step : p=p-1+1 := by omega
  have ep : a^p=a^(p-1)*a := by conv_lhs => rw [step,pow_succ]
  have eb : b^p=b^(p-1)*b := by conv_lhs => rw [step,pow_succ]
  have bp' : (b:ℤ)^p≤(a:ℤ)^(p-1)*b := by exact_mod_cast (show b^p≤a^(p-1)*b by rw [eb]; gcongr)
  have ep' : (a:ℤ)^p=(a:ℤ)^(p-1)*a := by exact_mod_cast ep
  have ib' : 2*(p:ℤ)<(a:ℤ)^(p-1) := by exact_mod_cast ib
  have ab' : (b:ℤ)<a := by exact_mod_cast ab
  have nonneg : 0≤(b:ℤ)^p := by positivity
  have ap : 0<(a:ℤ) := by omega
  constructor
  · have id := chord_factorization (a:ℤ) (b:ℤ) p
    have gt : (p:ℤ)<chordFactor a b p := by
      apply lt_of_mul_lt_mul_right (a:=(a:ℤ)-b) _ (by positivity)
      rw [id,ep']
      nlinarith only [bp',mul_pos (show (p:ℤ)<(a:ℤ)^(p-1) by omega |> sub_pos.mpr) (sub_pos.mpr ab')]
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact gt.trans_le (le_abs_self _)
  · have id := chord_factorization (a:ℤ) (-(b:ℤ)) p
    rw [po.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at id
    have gt : (p:ℤ)<chordFactor a (-(b:ℤ)) p := by
      apply lt_of_mul_lt_mul_right (a:=(a:ℤ)+b) _ (by positivity)
      rw [id,ep']
      nlinarith only [nonneg,mul_pos (sub_pos.mpr ib') ap,mul_nonneg (show 0≤(p:ℤ) by positivity) (sub_nonneg.mpr ab'.le)]
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs]
    exact gt.trans_le (le_abs_self _)

def signedEndpoint (plus : Bool) (b : ℕ) : ℤ := if plus then -(b:ℤ) else b

/-- The same rational ratio modulo each prime records the full prime-power
index, for a sum with odd index and for a difference with arbitrary index. -/
theorem signed_common_order {x y n p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (plus:Bool) :
    ∃ q:ℕ, q.Prime ∧ (q:ℤ)∣(x:ℤ)^n-(signedEndpoint plus y)^n ∧
      ¬(q:ℤ)∣signedEndpoint plus y ∧
      orderOf ((x:ZMod q)*((signedEndpoint plus y:ℤ):ZMod q)⁻¹)=p^(k+1) ∧ 2*p^(k+1)∣q-1 := by
  have po := pp.odd_of_ne_two (by omega)
  let j:=p^k
  have bj : 0<y^j := pow_pos yp _
  have lj : y^j<x^j := Nat.pow_lt_pow_left yx (pow_ne_zero _ pp.ne_zero)
  have marks := large_signed_factors bj lj p5 po
  have big : p<(chordFactor ((x:ℤ)^j) ((signedEndpoint plus y)^j) p).natAbs := by
    cases plus
    · exact_mod_cast marks.1
    · let oj : Odd j := po.pow
      change p<(chordFactor ((x:ℤ)^j) ((-(y:ℤ))^j) p).natAbs
      rw [oj.neg_pow]
      exact_mod_cast marks.2
  have c : IsCoprime (x:ℤ) (signedEndpoint plus y) := by
    cases plus
    · exact xy.cast (R:=ℤ)
    · exact (xy.cast (R:=ℤ)).neg_right
  obtain ⟨q,qq,dq,ny,order,last⟩ := primitive_order_from_factor pp po c big
  refine ⟨q,qq,?_,ny,by simpa only [Int.cast_natCast] using order,last⟩
  obtain ⟨m,hm⟩ := dv
  rw [hm,pow_mul,pow_mul]
  exact dq.trans (sub_dvd_pow_sub_pow ..)

theorem plus_prime_marks {x y z n m p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (odd:Odd n)
    (eq:x^n+y^n=z^m) :
    ∃ r q:ℕ, r.Prime ∧ r∣z ∧ r∣x+y ∧ q.Prime ∧ q∣z ∧ 2*p^(k+1)∣q-1 ∧ r≠q := by
  obtain ⟨q,qq,d,ny,order,last⟩ := signed_common_order yp yx xy pp p5 dv true
  simp only [signedEndpoint,if_true,odd.neg_pow,sub_neg_eq_add] at d
  have qz := qq.dvd_of_dvd_pow (show q∣z^m by rw [←eq]; exact_mod_cast d)
  obtain ⟨r,rr,rd⟩ := Nat.exists_prime_and_dvd (show x+y≠1 by omega)
  have rz := rr.dvd_of_dvd_pow (show r∣z^m by rw [←eq]; exact rd.trans (odd.nat_add_dvd_pow_add_pow x y))
  refine ⟨r,q,rr,rz,rd,qq,qz,last,?_⟩
  rintro rfl
  letI : Fact r.Prime := ⟨rr⟩
  have mod := (ZMod.natCast_eq_zero_iff _ _).mpr rd
  push_cast at mod
  have nz : (-(y:ZMod r))≠0 := by
    intro h
    exact ny ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [signedEndpoint] using h))
  have rat : (x:ZMod r)*((signedEndpoint true y:ℤ):ZMod r)⁻¹=1 := by
    simp only [signedEndpoint,if_true,Int.cast_neg,Int.cast_natCast]
    rw [show (x:ZMod r)= -y by linear_combination mod]
    exact mul_inv_cancel₀ nz
  have impossible : p^(k+1)=1 := order.symm.trans (by rw [rat,orderOf_one])
  simpa [pp.ne_one] using impossible

theorem gap_prime_marks {x y z n m p k:ℕ} (yp:0<y) (yx:y<x) (xy:x.Coprime y)
    (pp:p.Prime) (p5:5≤p) (dv:p^(k+1)∣n) (eq:y^n+z^m=x^n) :
    ∃ q:ℕ, q.Prime ∧ q∣z ∧ 2*p^(k+1)∣q-1 ∧ ¬q∣x-y := by
  obtain ⟨q,qq,d,ny,order,last⟩ := signed_common_order yp yx xy pp p5 dv false
  have eqZ : (x:ℤ)^n-(y:ℤ)^n=(z:ℤ)^m := by
    have ht : (y:ℤ)^n+(z:ℤ)^m=(x:ℤ)^n := by exact_mod_cast eq
    linear_combination -ht
  change (q:ℤ)∣(x:ℤ)^n-(y:ℤ)^n at d
  rw [eqZ] at d
  have qz := qq.dvd_of_dvd_pow (show q∣z^m by exact_mod_cast d)
  refine ⟨q,qq,qz,last,?_⟩
  intro diff
  letI : Fact q.Prime := ⟨qq⟩
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr diff
  rw [Nat.cast_sub yx.le] at e
  have ny' : (y:ZMod q)≠0 := fun h => ny ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [signedEndpoint] using h))
  have rat : (x:ZMod q)*((signedEndpoint false y:ℤ):ZMod q)⁻¹=1 := by
    simp only [signedEndpoint,Bool.false_eq_true,if_false,Int.cast_natCast,sub_eq_zero.mp e,mul_inv_cancel₀ ny']
  have impossible : 1=p^(k+1) := by simpa only [rat,orderOf_one] using order
  simpa [pp.ne_one] using impossible.symm

end BealLayers.CommonOrders

namespace BealLayers.ChordSupport

open BealLayers.CommonOrders

/-- At each odd prime step the chord acquires a prime outside its old support. -/
theorem fresh_chord_prime {z x p : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (hp : p.Prime) (ho : Odd p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ z^p - x^p ∧ ¬ q ∣ z-x ∧ 2*p ∣ q-1 := by
  have hz : 0 < z := by omega
  have hg := Finset.sum_lt_sum (s := Finset.range p) (f := fun _ => (1:ℕ))
    (g := fun i => z^i * x^(p-1-i))
    (fun i _ => Nat.mul_pos (Nat.pow_pos hz) (Nat.pow_pos hx))
    (show ∃ i ∈ Finset.range p, 1 < z^i*x^(p-1-i) from by
      refine ⟨1, Finset.mem_range.mpr hp.one_lt, ?_⟩
      have h : 0 < x^(p-1-1) := by positivity
      rw [pow_one]
      nlinarith)
  have hg' : p < ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by simpa using hg
  have habs : (chordFactor (z:ℤ) (x:ℤ) p).natAbs =
      ∑ i ∈ Finset.range p, z^i * x^(p-1-i) := by
    unfold chordFactor
    norm_cast
  have big : p < (chordFactor ((z:ℤ)^(p^0)) ((x:ℤ)^(p^0)) p).natAbs := by
    simpa only [pow_zero,pow_one,habs] using hg'
  obtain ⟨q,qq,div,unit,order,cong⟩ := primitive_order_from_factor hp ho (hc.cast (R:=ℤ)) big
  simp only [Nat.zero_add,pow_one,Int.cast_natCast] at div unit order cong
  have le := Nat.pow_le_pow_left hlt.le p
  have qdiv : q ∣ z^p-x^p := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_sub le]
    exact_mod_cast div
  refine ⟨q,qq,qdiv,?_,cong⟩
  intro old
  let : Fact q.Prime := ⟨qq⟩
  have equal := (ZMod.natCast_eq_zero_iff (z-x) q).mpr old
  rw [Nat.cast_sub hlt.le,sub_eq_zero] at equal
  have nx : (x:ZMod q) ≠ 0 := by
    intro zero
    have qx := (ZMod.natCast_eq_zero_iff x q).mp zero
    exact unit (by exact_mod_cast qx)
  rw [equal,mul_inv_cancel₀ nx,orderOf_one] at order
  exact hp.ne_one order.symm

/-- The count includes multiplicities in the exponent, and distinct primes in the chord. -/
theorem odd_chord_support_bound {z x d : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (ho : Odd d) :
    (z-x).primeFactors.card + ArithmeticFunction.cardFactors d ≤
      (z^d-x^d).primeFactors.card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d = 1
    · simp [one]
    have dp := ho.pos
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime one
    obtain ⟨k,hk⟩ := Nat.minFac_dvd d
    change d = p*k at hk
    have pk := hp.one_lt
    have kp : 0 < k := by by_contra! h; simp [Nat.le_zero.mp h] at hk; omega
    have klt : k < d := by nlinarith
    have od : Odd (p*k) := hk ▸ ho
    obtain ⟨po,ko⟩ := Nat.odd_mul.mp od
    have prior := ih k klt ko
    have hlt' := Nat.pow_lt_pow_left hlt kp.ne'
    have hr := fresh_chord_prime (Nat.pow_pos hx) hlt' ((hc.pow_left k).pow_right k) hp po
    obtain ⟨q,qq,dq,old,_⟩ := hr
    have h0 := (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt' hp.ne_zero)).ne'
    have mul := geom_sum₂_mul_of_ge hlt'.le p
    have incl := Nat.primeFactors_mono (show z^k-x^k ∣ (z^k)^p-(x^k)^p from
      mul ▸ dvd_mul_left _ _) h0
    have strict := Finset.ssubset_iff_subset_ne.mpr ⟨incl,by
      intro eq
      have mem := (Nat.mem_primeFactors.mpr ⟨qq,dq,h0⟩)
      rw [←eq] at mem
      exact old (Nat.mem_primeFactors.mp mem).2.1⟩
    have bound := Finset.card_lt_card strict
    rw [hk,Nat.mul_comm p k,pow_mul,pow_mul,ArithmeticFunction.cardFactors_mul kp.ne' hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
    omega

/-- A common odd mark on opposite sides of the equation is paid for by
distinct prime factors of the remaining base. -/
theorem odd_chord_power_support {z x b d r : ℕ} (hx : 0 < x) (hlt : x < z)
    (hc : z.Coprime x) (ho : Odd d) (hr : 0 < r) (he : x^d+b^r=z^d) :
    (z-x).primeFactors.card + ArithmeticFunction.cardFactors d ≤ b.primeFactors.card := by
  have bound := odd_chord_support_bound hx hlt hc ho
  rw [show z^d-x^d=b^r by omega,Nat.primeFactors_pow b hr.ne'] at bound
  exact bound

end BealLayers.ChordSupport

namespace BealLayers.ChordSupport

theorem odd_chord_factorization_lift {z x q n : ℕ} (lt : x < z) (co : z.Coprime x)
    (qq : q.Prime) (old : q ∣ z-x) (odd : Odd n) :
    (z^n-x^n).factorization q = (z-x).factorization q + n.factorization q := by
  let : Fact q.Prime := ⟨qq⟩
  have unit : ¬q ∣ z := by
    intro h
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt h
      ((Nat.dvd_sub_iff_right lt.le h).mp old)) co
  simp only [Nat.factorization_def _ qq]
  rcases qq.eq_two_or_odd with eq | oq
  · subst q
    have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two
      (show (2:ℤ) ∣ (z:ℤ)-x by rw [← Int.natCast_sub lt.le]; exact_mod_cast old)
      (show ¬(2:ℤ)∣(z:ℤ) by exact_mod_cast unit) (n:=n)
      (show ¬(2:ℤ) ∣ (n:ℤ) by exact_mod_cast odd.not_two_dvd_nat)
    have eqv : padicValNat 2 (z^n-x^n) = padicValNat 2 (z-x) := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left lt odd.pos.ne')),
        padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt lt),
        ← Int.natCast_emultiplicity,← Int.natCast_emultiplicity,
        Int.natCast_sub (Nat.pow_le_pow_left lt.le n),Int.natCast_sub lt.le]
      exact_mod_cast h
    rw [eqv,padicValNat.eq_zero_of_not_dvd odd.not_two_dvd_nat,add_zero]
  · exact padicValNat.pow_sub_pow (Nat.odd_iff.mpr oq) lt old unit odd.pos.ne'

private theorem mixed_chord_growth {z x a b : ℕ} (hx : 0<x) (xz : x<z)
    (ha : 3≤a) (hb : 5≤b) :
    (z^a-x^a)*(z^b-x^b)*a*b < z^(a*b)-x^(a*b) := by
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have z2 : 2≤z := by omega
  have ex : a-1+(b-1)+1+b ≤ a*(b-1) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
    simp only [show 3+i-1=2+i by omega,show 5+j-1=4+j by omega]
    nlinarith
  have aa : a ≤ 2^(a-1) := by have h := (a-1).lt_two_pow_self; omega
  have bb : b ≤ 2^(b-1) := by have h := (b-1).lt_two_pow_self; omega
  have scale : a*b < z^(a-1+(b-1)+1) := calc
    a*b ≤ 2^(a-1)*2^(b-1) := Nat.mul_le_mul aa bb
    _ = 2^(a-1+(b-1)) := (pow_add ..).symm
    _ < 2^(a-1+(b-1)+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left z2 _
  have cg : (z^b-x^b)*(a*b) < (z^a)^(b-1) := calc
    _ ≤ z^b*(a*b) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ < z^b*z^(a-1+(b-1)+1) := Nat.mul_lt_mul_of_pos_left scale (by positivity)
    _ = z^(a-1+(b-1)+1+b) := by rw [mul_comm,←pow_add]
    _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) ex
  have term := Finset.single_le_sum (f:=fun i => (z^a)^i*(x^a)^(b-1-i))
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show b-1<b by omega))
  simp only [Nat.sub_self,pow_zero,mul_one] at term
  have fact := geom_sum₂_mul_of_ge (Nat.pow_le_pow_left xz.le a) b
  rw [pow_mul,pow_mul,← fact]
  nlinarith only [Nat.mul_lt_mul_of_pos_right (cg.trans_le term)
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz ap.ne'))]

/-- Combining two odd exponent layers creates a prime invisible on both
intermediate chords. The indices themselves can be composite. -/
theorem mixed_chord_fresh_prime {z x a b : ℕ} (hx : 0<x) (xz : x<z)
    (co : z.Coprime x) (ao : Odd a) (bo : Odd b) (ha : 3≤a) (hb : 5≤b) :
    ∃ q : ℕ, q.Prime ∧ q ∣ z^(a*b)-x^(a*b) ∧ ¬q∣z^a-x^a ∧ ¬q∣z^b-x^b := by
  let D := fun t : ℕ => z^t - x^t
  have pos {t : ℕ} (t0 : 0<t) : 0<D t := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz t0.ne')
  have bound := mixed_chord_growth hx xz ha hb
  by_contra! no
  have dv : D (a*b) ∣ D a * D b * a * b := by
    apply (Nat.factorization_prime_le_iff_dvd (pos (Nat.mul_pos ao.pos bo.pos)).ne'
      (mul_pos (mul_pos (mul_pos (pos ao.pos) (pos bo.pos)) ao.pos) bo.pos).ne').mp
    intro q qq
    by_cases div : q ∣ D (a*b)
    · simp only [Nat.factorization_mul (pos ao.pos).ne' (pos bo.pos).ne',
        Nat.factorization_mul (mul_pos (pos ao.pos) (pos bo.pos)).ne' ao.pos.ne',
        Nat.factorization_mul (mul_pos (mul_pos (pos ao.pos) (pos bo.pos)) ao.pos).ne' bo.pos.ne',
        Finsupp.add_apply]
      by_cases qa : q ∣ D a
      · have h := odd_chord_factorization_lift (Nat.pow_lt_pow_left xz ao.pos.ne')
          ((co.pow_left a).pow_right a) qq qa bo
        change (z^(a*b)-x^(a*b)).factorization q ≤ _
        rw [pow_mul,pow_mul,h]
        change (D a).factorization q + _ ≤ _
        omega
      · have qb := no q qq div qa
        have h := odd_chord_factorization_lift (Nat.pow_lt_pow_left xz bo.pos.ne')
          ((co.pow_left b).pow_right b) qq qb ao
        change (z^(a*b)-x^(a*b)).factorization q ≤ _
        rw [Nat.mul_comm a b,pow_mul,pow_mul,h]
        change (D b).factorization q + _ ≤ _
        omega
    · simp [Nat.factorization_eq_zero_of_not_dvd div]
  exact bound.not_ge (Nat.le_of_dvd
    (mul_pos (mul_pos (mul_pos (pos ao.pos) (pos bo.pos)) ao.pos) bo.pos) dv)

/-- The same ratio tests every exponent at a prime in a primitive chord. -/
theorem chord_order_test {z x q t : ℕ} (xz : x<z) (co : z.Coprime x)
    (qq : q.Prime) (ht : 0<t) (dq : q ∣ z^t-x^t) (n : ℕ) :
    q ∣ z^n-x^n ↔ orderOf ((z:ZMod q)*(x:ZMod q)⁻¹) ∣ n := by
  let : Fact q.Prime := ⟨qq⟩
  have nx : (x:ZMod q) ≠ 0 := by
    intro zero
    have dx := (ZMod.natCast_eq_zero_iff x q).mp zero
    have dz := (Nat.dvd_sub_iff_left (Nat.pow_le_pow_left xz.le t) (dvd_pow dx ht.ne')).mp dq
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow dz) dx) co
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.pow_le_pow_left xz.le n),
    Nat.cast_pow,Nat.cast_pow,sub_eq_zero,orderOf_dvd_iff_pow_eq_one,← div_eq_mul_inv,div_pow,
    div_eq_one_iff_eq (pow_ne_zero _ nx)]

private theorem intermediate_order {z x t q : ℕ} (xz : x<z) (co : z.Coprime x)
    (pt : t.Prime) (qq : q.Prime) (dq : q ∣ z^t-x^t) (old : ¬q∣z-x) :
    orderOf ((z:ZMod q)*(x:ZMod q)⁻¹) = t := by
  have test := chord_order_test xz co qq pt.pos dq
  apply ((pt.dvd_iff_eq ?_).mp ((test t).mp dq)).symm
  intro one
  apply old
  simpa only [pow_one] using (test 1).mpr (by rw [one])

/-- Three primes distinguish the two prime-index chords and their joint chord,
by exact multiplicative orders of a single rational ratio. -/
theorem three_orders_on_mixed_chord {z x a b : ℕ} (hx : 0<x) (xz : x<z)
    (co : z.Coprime x) (ap : a.Prime) (bp : b.Prime) (ao : Odd a) (ab : a<b) :
    ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧
      u ∣ z^(a*b)-x^(a*b) ∧ v ∣ z^(a*b)-x^(a*b) ∧ w ∣ z^(a*b)-x^(a*b) ∧
      orderOf ((z:ZMod u)*(x:ZMod u)⁻¹) = a ∧ orderOf ((z:ZMod v)*(x:ZMod v)⁻¹) = b ∧
      orderOf ((z:ZMod w)*(x:ZMod w)⁻¹) = a*b := by
  have a3 : 3≤a := by have := ap.one_lt; have := Nat.odd_iff.mp ao; omega
  have bo := bp.odd_of_ne_two (by omega)
  have b5 : 5≤b := by have := Nat.odd_iff.mp bo; omega
  obtain ⟨u,pu,du,nu,_⟩ := fresh_chord_prime hx xz co ap ao
  obtain ⟨v,pv,dv,nv,_⟩ := fresh_chord_prime hx xz co bp bo
  obtain ⟨w,pw,dw,na,nb⟩ := mixed_chord_fresh_prime hx xz co ao bo a3 b5
  have ou := intermediate_order xz co ap pu du nu
  have ov := intermediate_order xz co bp pv dv nv
  have hab := Nat.mul_pos ap.pos bp.pos
  have test := chord_order_test xz co pw hab dw
  have hdiv := (test (a*b)).mp dw
  let o := orderOf ((z:ZMod w)*(x:ZMod w)⁻¹)
  have da : a ∣ o := by
    by_contra no
    exact nb ((test b).mpr ((ap.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_left hdiv))
  have db : b ∣ o := by
    by_contra no
    exact na ((test a).mpr ((bp.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_right hdiv))
  have cp := (Nat.coprime_primes ap bp).mpr ab.ne
  have ou' := (chord_order_test xz co pu ap.pos du (a*b)).mpr
    (ou ▸ dvd_mul_right a b)
  have ov' := (chord_order_test xz co pv bp.pos dv (a*b)).mpr
    (ov ▸ dvd_mul_left b a)
  exact ⟨u,v,w,pu,pv,pw,ou',ov',dw,ou,ov,Nat.dvd_antisymm hdiv (cp.mul_dvd_of_dvd_of_dvd da db)⟩

/-- Opposite-side marks sharing two distinct odd primes force at least
three distinct primes on the remaining base. -/
theorem mixed_chord_output_three {z x c d r a b : ℕ} (hx : 0<x) (xz : x<z)
    (co : z.Coprime x) (ap : a.Prime) (bp : b.Prime) (ao : Odd a) (ab : a<b)
    (mark : a*b ∣ d) (hd : 0<d) (hr : 0<r) (eq : x^d+c^r=z^d) : 3≤c.primeFactors.card := by
  obtain ⟨u,v,w,pu,pv,pw,du,dv,dw,ou,ov,ow⟩ := three_orders_on_mixed_chord hx xz co ap bp ao ab
  obtain ⟨k,hk⟩ := mark
  have cpos : 0<c := by
    have hlt := Nat.pow_lt_pow_left xz hd.ne'
    by_contra! h
    simp [Nat.le_zero.mp h,zero_pow hr.ne'] at eq
    omega
  have divides : z^(a*b)-x^(a*b) ∣ z^d-x^d := by
    rw [hk,pow_mul z (a*b) k,pow_mul x (a*b) k]
    exact (geom_sum₂_mul_of_ge (Nat.pow_le_pow_left xz.le (a*b)) k) ▸ dvd_mul_left _ _
  have mem {p : ℕ} (pp : p.Prime) (h : p ∣ z^(a*b)-x^(a*b)) : p ∈ c.primeFactors := by
    apply pp.mem_primeFactors _ cpos.ne'
    apply pp.dvd_of_dvd_pow (n:=r)
    rw [show c^r=z^d-x^d by omega]
    exact h.trans divides
  have uv : u≠v := by rintro rfl; omega
  have low : a < a*b ∧ b < a*b := by have := ap.one_lt; have := bp.one_lt; constructor <;> nlinarith
  have uw : u≠w := by rintro rfl; omega
  have vw : v≠w := by rintro rfl; omega
  have inc : ({u,v,w}:Finset ℕ) ⊆ c.primeFactors := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro (mem pu du) (And.intro (mem pv dv) (mem pw dw))
  simpa [uv,uw,vw] using Finset.card_le_card inc

end BealLayers.ChordSupport

namespace BealLayers.LocalGlobal

private theorem binomial_three_terms (x y : ℤ) (n : ℕ) :
    ∃ t : ℤ, (x+y)^(n+2) = x^(n+2) + (n+2 : ℕ)*x^(n+1)*y +
      ((n+2).choose 2 : ℕ)*x^n*y^2 + y^3*t := by
  induction n with
  | zero => exact ⟨0, by norm_num; ring⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(x+y)*t + ((n+2).choose 2 : ℕ)*x^n, ?_⟩
    rw [show n+1+2 = (n+2)+1 by omega, pow_succ (x+y), ht, Nat.choose_succ_succ (n+2) 1,
      Nat.choose_one_right]
    push_cast
    ring

/-- In a ramified odd-prime cyclotomic factor the residual factor equals
the Fermat power of either summand modulo the entire linear factor. -/
theorem ramified_cofactor_residue {U V d t : ℕ} (lp : 0 < U+V) (dp : d.Prime)
    (od : Odd d) (dg : 3 ≤ d) (dl : d ∣ U+V)
    (fac : U^d+V^d = (U+V)*(d*t)) : U^(d-1) ≡ t [MOD U+V] := by
  let L : ℤ := (U:ℤ) + V
  let x : ℤ := -(U:ℤ)
  have ln : L ≠ 0 := by dsimp [L]; exact_mod_cast lp.ne'
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast dp.ne_zero
  obtain ⟨k, hk⟩ := dp.dvd_choose_self (k:=2) (by decide) (by omega)
  have ck : ((d.choose 2 : ℕ):ℤ) = (d:ℤ)*k := by exact_mod_cast hk
  obtain ⟨w, hw⟩ := dl
  have wl : L=(d:ℤ)*w := by dsimp [L]; exact_mod_cast hw
  have f : (U:ℤ)^d+(V:ℤ)^d = L*((d:ℤ)*t) := by dsimp [L]; exact_mod_cast fac
  have first : x^d = -(U:ℤ)^d := od.neg_pow _
  have ee : Even (d-1) := by obtain ⟨i,hi⟩ := od; exact ⟨i,by omega⟩
  have second : x^(d-1) = (U:ℤ)^(d-1) := ee.neg_pow _
  obtain ⟨z, hz⟩ := binomial_three_terms x L (d-2)
  rw [show d-2+2=d by omega, show d-2+1=d-1 by omega,
    show x+L=(V:ℤ) by dsimp [x,L]; ring, first, second] at hz
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  change L ∣ (t:ℤ) - (U:ℤ)^(d-1)
  refine ⟨(k:ℤ)*x^(d-2) + w*z, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ln dn)
  calc
    (L*(d:ℤ))*((t:ℤ)-(U:ℤ)^(d-1)) =
        ((d.choose 2 : ℕ):ℤ)*x^(d-2)*L^2 + L^3*z := by linear_combination hz - f
    _ = (L*(d:ℤ))*(L*((k:ℤ)*x^(d-2)+w*z)) := by
        rw [ck]
        linear_combination L^2*z*wl

/-- At the ramified prime, both summands satisfy the same Fermat congruence
up to the lesser of the linear precision and the exact order of the
complementary prime power minus one. -/
theorem two_prime_ramified_precision {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      U^(d-1) ≡ q^(r*b) [MOD U+V] ∧ V^(d-1) ≡ q^(r*b) [MOD U+V] ∧
      (∀ k : ℕ, k ≤ r*a-1 → k ≤ padicValNat d (q-1) + padicValNat d (r*b) →
        U^(d-1) ≡ 1 [MOD d^k] ∧ V^(d-1) ≡ 1 [MOD d^k]) ∧
      ((d ∣ r*b ∨ d^2 ∣ q-1) →
        U^(d-1) ≡ 1 [MOD d^2] ∧ V^(d-1) ≡ 1 [MOD d^2]) := by
  obtain ⟨p,q,a,b,pp,qq,pq,ap,bp,cf,lw,qu,qm⟩ :=
    two_prime_odd_layer up vp co dp od dg rg eq card
  rw [Nat.gcd_eq_right dl] at lw qu
  have dd : d ∣ p^(r*a) := lw ▸ dvd_mul_left _ _
  have pd := (Nat.prime_dvd_prime_iff_eq dp pp).mp (dp.dvd_of_dvd_pow dd)
  subst p
  have ra : 3 ≤ r*a := (by simpa using Nat.mul_le_mul_left r ap : r ≤ r*a) |> rg.trans
  have rb : 0 < r*b := Nat.mul_pos (by omega) bp
  have lf : U+V = d^(r*a-1) := by
    apply Nat.eq_of_mul_eq_mul_right dp.pos
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r*a)]
  have fac : U^d+V^d = (U+V)*(d*q^(r*b)) := by
    rw [← qu, mul_comm (U+V), Nat.div_mul_cancel (od.nat_add_dvd_pow_add_pow _ _)]
  have ru := ramified_cofactor_residue (by omega : 0 < U+V) dp od dg dl fac
  have rv : V^(d-1) ≡ q^(r*b) [MOD U+V] := by
    simpa only [add_comm V U] using ramified_cofactor_residue
      (by omega : 0 < V+U) dp od dg (by simpa only [add_comm V U] using dl)
      (by simpa only [add_comm V U, add_comm (V^d) (U^d)] using fac)
  have dq : d ∣ q-1 := (dvd_mul_left d 2).trans qm
  have qg := qq.one_lt
  have dne : ¬ d ∣ q := fun dv => pq ((Nat.prime_dvd_prime_iff_eq dp qq).mp dv)
  let : Fact d.Prime := ⟨dp⟩
  have lte : padicValNat d (q^(r*b)-1) = padicValNat d (q-1) + padicValNat d (r*b) := by
    simpa only [one_pow] using padicValNat.pow_sub_pow od qg dq dne rb.ne'
  have qp : 1 < q^(r*b) := one_lt_pow₀ qg rb.ne'
  have prec (k : ℕ) (kl : k ≤ r*a-1) (kv : k ≤ padicValNat d (q-1) + padicValNat d (r*b)) :
      U^(d-1) ≡ 1 [MOD d^k] ∧ V^(d-1) ≡ 1 [MOD d^k] := by
    have dv : d^k ∣ U+V := lf ▸ pow_dvd_pow d kl
    have ev : d^k ∣ q^(r*b)-1 :=
      (padicValNat_dvd_iff_le (by omega : q^(r*b)-1 ≠ 0)).mpr (lte ▸ kv)
    have mo : q^(r*b) ≡ 1 [MOD d^k] := ((Nat.modEq_iff_dvd' qp.le).mpr ev).symm
    exact ⟨(ru.of_dvd dv).trans mo,(rv.of_dvd dv).trans mo⟩
  refine ⟨q,a,b,qq,pq,ap,bp,cf,lf,qm,ru,rv,prec,?_⟩
  intro hh
  apply prec 2 (by omega)
  have nn : q-1 ≠ 0 := by omega
  have q1 : 1 ≤ padicValNat d (q-1) :=
    (padicValNat_dvd_iff_le nn).mp (by simpa using dq : d^1 ∣ q-1)
  rcases hh with dr | dd2
  · have b1 := (padicValNat_dvd_iff_le rb.ne').mp (by simpa using dr : d^1 ∣ r*b)
    omega
  · have q2 := (padicValNat_dvd_iff_le nn).mp dd2
    omega

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- Read the first base-d digit of a principal unit raised to a power. -/
theorem principal_unit_first_digit {X q d e : ℕ} (xp : 0 < X) (qp : 0 < q)
    (dp : 0 < d) (dq : d ∣ q-1) (h : X ≡ q^e [MOD d^2]) :
    (X-1)/d ≡ e*((q-1)/d) [MOD d] := by
  let s := (q-1)/d
  have ds : d*s = q-1 := Nat.mul_div_cancel' dq
  have qs : q = 1+d*s := by omega
  have expand (n : ℕ) : ∃ z : ℕ, (1+d*s)^n = 1+d*(n*s) + z*d^2 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      exact ⟨z*(1+d*s)+n*s^2, by rw [pow_succ, hz]; ring⟩
  obtain ⟨z,hz⟩ := expand e
  rw [← qs] at hz
  rw [hz] at h
  have h1 : X ≡ 1+d*(e*s) [MOD d^2] := by simpa using h
  have m : X-1 ≡ d*(e*s) [MOD d^2] := by
    apply Nat.ModEq.add_left_cancel' 1
    rwa [show 1+(X-1)=X by omega]
  have dd : d ∣ X-1 := Nat.modEq_zero_iff_dvd.mp
    ((m.of_dvd (dvd_pow_self d (by decide : 2 ≠ 0))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d _)))
  apply Nat.ModEq.mul_left_cancel' dp.ne'
  rw [Nat.mul_div_cancel' dd, ← pow_two]
  exact m

/-- In the ramified two-prime branch, the two Fermat quotients determine the
exponent of the complementary prime modulo d as soon as the coefficients
are units. This includes the case d does not divide the output exponent. -/
theorem two_prime_ramified_exponent_digit {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      (U^(d-1)-1)/d ≡ r*b*((q-1)/d) [MOD d] ∧
      (V^(d-1)-1)/d ≡ r*b*((q-1)/d) [MOD d] ∧
      (¬d ∣ r → ¬d^2 ∣ q-1 → ∀ j : ℕ,
        (U^(d-1)-1)/d ≡ r*j*((q-1)/d) [MOD d] → j ≡ b [MOD d]) := by
  obtain ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,ru,rv,_,_⟩ :=
    two_prime_ramified_precision up vp co dp od dg rg eq card dl
  have ra : 3 ≤ r*a := rg.trans (by simpa using Nat.mul_le_mul_left r ap)
  have d2l : d^2 ∣ U+V := lf ▸ pow_dvd_pow d (by omega)
  have divq : d ∣ q-1 := (dvd_mul_left d 2).trans qm
  have ud := principal_unit_first_digit (pow_pos up _) qq.pos dp.pos divq (ru.of_dvd d2l)
  have vd := principal_unit_first_digit (pow_pos vp _) qq.pos dp.pos divq (rv.of_dvd d2l)
  refine ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,ud,vd,?_⟩
  intro dr d2q j hj
  have dc : ¬ d ∣ (q-1)/d := by
    intro h
    exact d2q (by simpa only [pow_two, Nat.mul_div_cancel' divq] using Nat.mul_dvd_mul_left d h)
  let : Fact d.Prime := ⟨dp⟩
  have coeff : ((r : ZMod d) * (((q-1)/d : ℕ) : ZMod d)) ≠ 0 :=
    mul_ne_zero (fun h => dr ((ZMod.natCast_eq_zero_iff _ _).mp h))
      (fun h => dc ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have prod := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hj.symm.trans ud)
  push_cast at prod
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  apply mul_left_cancel₀ coeff
  linear_combination prod

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- The exact exponent period of a positive principal unit modulo powers
of an odd prime, with an additional exponent r. -/
theorem principal_unit_exponent_period {d q r : ℕ} (dp : d.Prime) (od : Odd d)
    (qg : 1 < q) (dq : d ∣ q-1) (rp : 0 < r) (N j b : ℕ) :
    q^(r*j) ≡ q^(r*b) [MOD d^N] ↔
      j ≡ b [MOD d^(N - (padicValNat d (q-1) + padicValNat d r))] := by
  let : Fact d.Prime := ⟨dp⟩
  have dn : ¬ d ∣ q := by
    intro h
    have hh := Nat.dvd_sub h dq
    rw [show q-(q-1)=1 by omega] at hh
    exact dp.not_dvd_one hh
  have sorted (a k : ℕ) :
      q^(r*a) ≡ q^(r*(a+k)) [MOD d^N] ↔
        a ≡ a+k [MOD d^(N-(padicValNat d (q-1)+padicValNat d r))] := by
    by_cases kz : k=0
    · subst k
      exact ⟨fun _ => Nat.ModEq.rfl, fun _ => Nat.ModEq.rfl⟩
    have rk : r*k ≠ 0 := mul_ne_zero rp.ne' kz
    have qp : 0 < q^(r*a) := pow_pos (by omega) _
    have qk := one_lt_pow₀ qg rk
    have qpnd : ¬ d ∣ q^(r*a) := fun h => dn (dp.dvd_of_dvd_pow h)
    have diff : q^(r*(a+k))-q^(r*a) = q^(r*a)*(q^(r*k)-1) := by
      rw [Nat.mul_add, pow_add, Nat.mul_sub, mul_one]
    have posdiff : q^(r*k)-1 ≠ 0 := by omega
    have val : padicValNat d (q^(r*k)-1) =
        padicValNat d (q-1)+padicValNat d r+padicValNat d k := by
      have hh := padicValNat.pow_sub_pow od qg dq dn rk
      simpa only [one_pow, padicValNat.mul rp.ne' kz, add_assoc] using hh
    have le : q^(r*a) ≤ q^(r*(a+k)) := Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left r (by omega))
    rw [Nat.modEq_iff_dvd' le,Nat.modEq_iff_dvd' (show a ≤ a+k by omega),
      show a+k-a=k by omega, diff, padicValNat_dvd_iff_le (mul_ne_zero qp.ne' posdiff),
      padicValNat.mul qp.ne' posdiff, padicValNat.eq_zero_of_not_dvd qpnd,
      zero_add, val, padicValNat_dvd_iff_le kz]
    omega
  rcases le_total j b with jb | bj
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le jb
    exact sorted j k
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le bj
    exact ⟨fun h => ((sorted b k).mp h.symm).symm,fun h => ((sorted b k).mpr h.symm).symm⟩

/-- Exactly the same exponent residue class matches either ramified
summand modulo the full linear factor. -/
theorem two_prime_ramified_exponent_period {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧ ∀ j : ℕ,
      let M := d^((r*a-1)-(padicValNat d (q-1)+padicValNat d r))
      (q^(r*j) ≡ U^(d-1) [MOD U+V] ↔ j ≡ b [MOD M]) ∧
      (q^(r*j) ≡ V^(d-1) [MOD U+V] ↔ j ≡ b [MOD M]) := by
  obtain ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,ru,rv,_,_⟩ :=
    two_prime_ramified_precision up vp co dp od dg rg eq card dl
  refine ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,?_⟩
  intro j
  have hh := principal_unit_exponent_period dp od qq.one_lt ((dvd_mul_left d 2).trans qm)
    (by omega : 0 < r) (r*a-1) j b
  rw [← lf] at hh
  exact ⟨⟨fun h => hh.mp (h.trans ru),fun h => (hh.mpr h).trans ru.symm⟩,
    ⟨fun h => hh.mp (h.trans rv),fun h => (hh.mpr h).trans rv.symm⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem complementary_exponent_height {U V C q d r a b : ℕ}
    (dp : d.Prime) (qq : q.Prime) (rp : 0 < r) (bp : 0 < b)
    (fac : C=d^a*q^b) (lf : U+V=d^(r*a-1)) (eq : U^d+V^d=C^r) :
    padicValNat d (q-1)*b < (d-1)*a := by
  let : Fact d.Prime := ⟨dp⟩
  let s := padicValNat d (q-1)
  have dq : d^s < q := by
    have qg := qq.one_lt
    have dv := (padicValNat_dvd_iff_le (by omega : q-1 ≠ 0)).mpr (le_refl s)
    have := Nat.le_of_dvd (by omega : 0 < q-1) dv
    omega
  have pows : d^(r*(a+s*b)) < d^(r*(a*d)) := calc
    _ = d^(r*a)*(d^s)^(r*b) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ < d^(r*a)*q^(r*b) := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left dq (mul_pos rp bp).ne') (pow_pos dp.pos _)
    _ = C^r := by
      rw [fac, mul_pow, ← pow_mul, ← pow_mul, mul_comm a r, mul_comm b r]
    _ ≤ (U+V)^d := eq ▸ pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) dp.ne_zero
    _ ≤ _ := by
      rw [lf, ← pow_mul, ← mul_assoc r a d]
      exact Nat.pow_le_pow_right dp.pos (Nat.mul_le_mul_right d (Nat.sub_le _ _))
  have bound : a+s*b < a*d := Nat.lt_of_mul_lt_mul_left ((Nat.pow_lt_pow_iff_right dp.one_lt).mp pows)
  rw [Nat.sub_mul, one_mul, mul_comm d a]
  change s*b < a*d-a
  omega

/-- In the height range forced by positivity, a sufficiently precise
ramified congruence determines the ordinary natural exponent b. The
precision always suffices if q is 1 modulo d but not modulo its square,
and d does not divide the output exponent. -/
theorem two_prime_ramified_integer_recovery {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      let s := padicValNat d (q-1)
      let M := d^((r*a-1)-(s+padicValNat d r))
      let H := (d-1)*a
      s*b < H ∧
        (H ≤ s*M → ∀ j : ℕ, s*j < H →
          (q^(r*j) ≡ U^(d-1) [MOD U+V] ↔ j=b) ∧
          (q^(r*j) ≡ V^(d-1) [MOD U+V] ↔ j=b)) ∧
        (¬d ∣ r → ¬d^2 ∣ q-1 → H ≤ s*M) := by
  obtain ⟨q,a,b,qq,dq,ap,bp,fac,lf,qm,period⟩ :=
    two_prime_ramified_exponent_period up vp co dp od dg rg eq card dl
  have ht := complementary_exponent_height dp qq (by omega : 0 < r) bp fac lf eq
  refine ⟨q,a,b,qq,dq,ap,bp,fac,lf,qm,ht,?_,?_⟩
  · intro room j hj
    have bl := Nat.lt_of_mul_lt_mul_left (ht.trans_le room)
    have jl := Nat.lt_of_mul_lt_mul_left (hj.trans_le room)
    have test : j ≡ b [MOD d^((r*a-1)-(padicValNat d (q-1)+padicValNat d r))] ↔ j=b := by
      simp only [Nat.ModEq, Nat.mod_eq_of_lt jl, Nat.mod_eq_of_lt bl]
    exact ⟨(period j).1.trans test,(period j).2.trans test⟩
  · intro dr dq2
    let : Fact d.Prime := ⟨dp⟩
    have qg := qq.one_lt
    have nzero : q-1 ≠ 0 := by omega
    have dq1 : d^1 ∣ q-1 := by simpa using (dvd_mul_left d 2).trans qm
    have s1 : padicValNat d (q-1) = 1 := by
      have lo := (padicValNat_dvd_iff_le nzero).mp dq1
      have hi := mt (padicValNat_dvd_iff_le nzero).mpr dq2
      omega
    rw [s1, padicValNat.eq_zero_of_not_dvd dr, add_zero, one_mul]
    calc
      (d-1)*a ≤ d*a := Nat.mul_le_mul_right a (Nat.sub_le _ _)
      _ ≤ d^a := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
        rw [pow_succ']
        exact Nat.mul_le_mul_left d (n.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) n))
      _ ≤ _ := by
        have mul3 := Nat.mul_le_mul_right a rg
        exact Nat.pow_le_pow_right dp.pos (by omega)

end BealLayers.LocalGlobal

namespace BealLayers.ChordSupport

/-- At each supporting prime, the valuation separates into a quantity
depending on the endpoints alone and the valuation of the odd index. -/
theorem fermat_chord_valuation {z x d q : ℕ} (xz : x<z) (co : z.Coprime x)
    (od : Odd d) (qq : q.Prime) (hit : q ∣ z^d-x^d) :
    (z^d-x^d).factorization q =
      (z^(q-1)-x^(q-1)).factorization q + d.factorization q := by
  let : Fact q.Prime := ⟨qq⟩
  have nox : ¬q∣x := by
    intro h
    have hz := (Nat.dvd_sub_iff_left (Nat.pow_le_pow_left xz.le d) (dvd_pow h od.pos.ne')).mp hit
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow hz) h) co
  have noz : ¬q∣z := by
    intro h
    have hx := (Nat.dvd_sub_iff_right (Nat.pow_le_pow_left xz.le d) (dvd_pow h od.pos.ne')).mp hit
    exact nox (qq.dvd_of_dvd_pow hx)
  have nx : (x:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff x q).mp nox
  have nz : (z:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff z q).mp noz
  have fresh : q ∣ z^(q-1)-x^(q-1) := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.pow_le_pow_left xz.le _),
      Nat.cast_pow,Nat.cast_pow,sub_eq_zero,ZMod.pow_card_sub_one_eq_one nz,
      ZMod.pow_card_sub_one_eq_one nx]
  rcases qq.eq_two_or_odd with two | oq
  · subst q
    simp only [show 2-1=1 by decide,pow_one] at fresh ⊢
    exact odd_chord_factorization_lift xz co Nat.prime_two fresh od
  have qm : 0<q-1 := by have := qq.one_lt; omega
  have lte := padicValNat.pow_sub_pow (Nat.odd_iff.mpr oq)
    (Nat.pow_lt_pow_left xz od.pos.ne') hit (fun h => noz (qq.dvd_of_dvd_pow h)) qm.ne'
  have nr : ¬q∣q-1 := fun h => (Nat.le_of_dvd qm h).not_gt (by omega)
  rw [padicValNat.eq_zero_of_not_dvd nr,add_zero] at lte
  have ext := odd_chord_factorization_lift (Nat.pow_lt_pow_left xz qm.ne')
    ((co.pow_left _).pow_right _) qq fresh od
  simp only [Nat.factorization_def _ qq] at ext ⊢
  rw [← pow_mul,← pow_mul,Nat.mul_comm d (q-1),pow_mul,pow_mul] at lte
  exact lte.symm.trans ext

/-- A finite exact test for a common natural root. The Fermat chord at q
depends only on the two endpoints, while d provides an explicit correction. -/
theorem odd_chord_integer_root_iff {z x d r : ℕ} (xz : x<z) (co : z.Coprime x)
    (od : Odd d) :
    (∃ c : ℕ, z^d-x^d=c^r) ↔ ∀ q ∈ (z^d-x^d).primeFactors,
      r ∣ (z^(q-1)-x^(q-1)).factorization q + d.factorization q := by
  rw [BealLayers.LocalGlobal.power_iff_factorization
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz od.pos.ne'))]
  exact forall_congr' fun q => forall_congr' fun h =>
    (fermat_chord_valuation xz co od (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)) ▸ Iff.rfl

/-- Every supporting prime coprime to the index forces a Fermat congruence
through the full precision of the global power. -/
theorem unramified_chord_power_congruence {z x d r c q : ℕ} (xz : x<z)
    (co : z.Coprime x) (od : Odd d) (qq : q.Prime) (hit : q ∣ z^d-x^d)
    (nd : ¬q∣d) (eq : z^d-x^d=c^r) : z^(q-1) ≡ x^(q-1) [MOD q^r] := by
  have zp := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz od.pos.ne')
  have F := fermat_chord_valuation xz co od qq hit
  rw [Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at F
  have dv := (odd_chord_integer_root_iff (r:=r) xz co od).mp ⟨c,eq⟩ q
    (qq.mem_primeFactors hit zp.ne')
  rw [Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at dv
  have pos := (qq.dvd_iff_one_le_factorization zp.ne').mp hit
  rw [F] at pos
  have qm : 0<q-1 := by have := qq.one_lt; omega
  have le := Nat.pow_le_pow_left xz.le (q-1)
  have good := (qq.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz qm.ne')).ne').mpr
    (Nat.le_of_dvd (by omega) dv)
  exact ((Nat.modEq_iff_dvd' le).mpr good).symm

end BealLayers.ChordSupport

namespace BealLayers.ChordSupport

private theorem signs_exclusive {a b q : ℕ} (le : b≤a) (qq : q.Prime) (oq : Odd q)
    (unit : ¬q∣a) (plus : q∣a+b) (minus : q∣a-b) : False := by
  have dd : q∣2*a := (show a+b+(a-b)=2*a by omega) ▸ dvd_add plus minus
  have q2 := (qq.dvd_mul.mp dd).resolve_right unit
  exact oq.not_two_dvd_nat (by rw [(Nat.prime_dvd_prime_iff_eq qq Nat.prime_two).mp q2])

/-- The odd local places use the same Fermat chord for a sum and a difference.
At the dyadic place an odd sum uses the linear sum of its endpoints. -/
theorem fermat_sum_valuation {z x d q : ℕ} (xz : x<z) (co : z.Coprime x)
    (od : Odd d) (qq : q.Prime) (hit : q ∣ z^d+x^d) :
    (z^d+x^d).factorization q =
      (if q=2 then (z+x).factorization q else (z^(q-1)-x^(q-1)).factorization q)
        + d.factorization q := by
  let : Fact q.Prime := ⟨qq⟩
  have zp : 0<z := by omega
  by_cases two : q=2
  · subst q
    rw [if_pos rfl]
    apply BealLayers.LocalGlobal.odd_linear_multiplicity zp co od Nat.prime_two
    have sq (a : ZMod 2) : a^d=a := by
      fin_cases a
      · exact zero_pow od.pos.ne'
      · exact one_pow _
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at h
    rw [sq,sq] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using h
  rw [if_neg two]
  have oq := qq.odd_of_ne_two two
  have noz : ¬q∣z := by
    intro h
    have dx := (Nat.dvd_add_iff_right (dvd_pow h od.pos.ne')).mpr hit
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt h (qq.dvd_of_dvd_pow dx)) co
  have nox : ¬q∣x := by
    intro h
    have dz := (Nat.dvd_add_iff_left (dvd_pow h od.pos.ne')).mpr hit
    exact noz (qq.dvd_of_dvd_pow dz)
  have qm : 0<q-1 := by have := qq.one_lt; omega
  have flt : q ∣ z^(q-1)-x^(q-1) := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.pow_le_pow_left xz.le _),
      Nat.cast_pow,Nat.cast_pow,sub_eq_zero,
      ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff z q).mp noz),
      ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff x q).mp nox)]
  have fac (t : ℕ) : (z^2)^t-(x^2)^t=(z^t+x^t)*(z^t-x^t) := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm 2 t,pow_mul,pow_mul,Nat.pow_two_sub_pow_two]
  have big := fermat_chord_valuation (Nat.pow_lt_pow_left xz (by decide : 2≠0))
    ((co.pow_left 2).pow_right 2) od qq (fac d ▸ dvd_mul_of_dvd_left hit _)
  rw [fac,fac,Nat.factorization_mul (by positivity)
        (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz od.pos.ne')).ne',
      Nat.factorization_mul (by positivity)
        (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz qm.ne')).ne',Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (signs_exclusive (Nat.pow_le_pow_left xz.le d) qq oq
        (fun h => noz (qq.dvd_of_dvd_pow h)) hit),
      Nat.factorization_eq_zero_of_not_dvd (fun h => signs_exclusive (Nat.pow_le_pow_left xz.le (q-1))
        qq oq (fun v => noz (qq.dvd_of_dvd_pow v)) h flt),add_zero,zero_add] at big
  exact big

/-- An integer root exists precisely when all the local Fermat valuations
have the required residue after correcting for the common index. -/
theorem odd_sum_integer_root_iff {z x d r : ℕ} (xz : x<z) (co : z.Coprime x) (od : Odd d) :
    (∃ c : ℕ, z^d+x^d=c^r) ↔ ∀ q ∈ (z^d+x^d).primeFactors,
      r ∣ (if q=2 then (z+x).factorization q else (z^(q-1)-x^(q-1)).factorization q)
        + d.factorization q := by
  have zp : 0<z := by omega
  rw [BealLayers.LocalGlobal.power_iff_factorization (show 0<z^d+x^d by positivity)]
  exact forall_congr' fun q => forall_congr' fun h =>
    (fermat_sum_valuation xz co od (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)) ▸ Iff.rfl

/-- Whether a prime sees the sum is an order test on the signed ratio
of the endpoints. This changes with the index only through divisibility. -/
theorem signed_order_hits_sum {z x q d : ℕ} (qq : q.Prime) (nx : ¬q∣x) (od : Odd d) :
    q ∣ z^d+x^d ↔ orderOf ((-(z:ZMod q))*(x:ZMod q)⁻¹) ∣ d := by
  let : Fact q.Prime := ⟨qq⟩
  have nz := mt (ZMod.natCast_eq_zero_iff x q).mp nx
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,
    orderOf_dvd_iff_pow_eq_one,← div_eq_mul_inv,div_pow,div_eq_one_iff_eq (pow_ne_zero _ nz),
    od.neg_pow]
  constructor <;> intro h <;> linear_combination -h

/-- The same endpoints can now be tested over varying odd indices, using only
the signed ratio order and the Fermat valuation at each local place. -/
theorem odd_sum_integer_root_iff_local_orders {z x d r : ℕ} (xz : x<z)
    (co : z.Coprime x) (od : Odd d) :
    (∃ c : ℕ, z^d+x^d=c^r) ↔ ∀ q : ℕ, q.Prime → ¬q∣x →
      orderOf ((-(z:ZMod q))*(x:ZMod q)⁻¹) ∣ d →
      r ∣ (if q=2 then (z+x).factorization q else (z^(q-1)-x^(q-1)).factorization q)
        + d.factorization q := by
  rw [odd_sum_integer_root_iff xz co od]
  have zp : 0<z := by omega
  constructor
  · intro bound q qq nx dv
    exact bound q (qq.mem_primeFactors ((signed_order_hits_sum qq nx od).mpr dv) (by positivity))
  · intro bound q mem
    obtain ⟨qq,hit,_⟩ := Nat.mem_primeFactors.mp mem
    have nx : ¬q∣x := by
      intro h
      have dz := (Nat.dvd_add_iff_left (dvd_pow h od.pos.ne')).mpr hit
      exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qq.dvd_of_dvd_pow dz) h) co
    exact bound q qq nx ((signed_order_hits_sum qq nx od).mp hit)

/-- A single ordinary Fermat valuation excludes a whole family of odd input
indices and every output exponent at least two. -/
theorem ordinary_prime_excludes_odd_sum {z x d r q : ℕ} (xz : x<z) (co : z.Coprime x)
    (od : Odd d) (qq : q.Prime) (q2 : q≠2) (nx : ¬q∣x) (nd : ¬q∣d)
    (hit : orderOf ((-(z:ZMod q))*(x:ZMod q)⁻¹) ∣ d)
    (simple : (z^(q-1)-x^(q-1)).factorization q=1) (hr : 2≤r) :
    ¬∃ c : ℕ, z^d+x^d=c^r := by
  intro root
  have bound := (odd_sum_integer_root_iff_local_orders xz co od).mp root q qq nx hit
  rw [if_neg q2,simple,Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at bound
  have := Nat.dvd_one.mp bound
  omega

end BealLayers.ChordSupport

namespace BealLayers.LocalGlobal

private theorem positive_power_sum_window {U V d : ℕ} (up : 0 < U) (vp : 0 < V)
    (dg : 2 ≤ d) :
    U^d+V^d < (U+V)^d ∧ (U+V)^d ≤ 2^(d-1)*(U^d+V^d) := by
  refine ⟨?_, add_pow_le (Nat.zero_le U) (Nat.zero_le V) d⟩
  have su : U^(d-1) < (U+V)^(d-1) := Nat.pow_lt_pow_left (by omega) (by omega)
  have sv : V^(d-1) < (U+V)^(d-1) := Nat.pow_lt_pow_left (by omega) (by omega)
  have step (x : ℕ) : x^d = x^(d-1)*x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [step U,step V,step (U+V),mul_add]
  exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right su up) (Nat.mul_lt_mul_of_pos_right sv vp)

/-- Within a multiplicative height window of width W, a congruence class
in the exponent selects at most one term when its growth factor reaches W. -/
theorem exponent_unique_in_height_window {q r T M W Z j b : ℕ} (qp : 0 < q)
    (room : W ≤ q^(r*M)) (jb : j ≡ b [MOD M])
    (jw : T*q^(r*j) < Z ∧ Z ≤ W*(T*q^(r*j)))
    (bw : T*q^(r*b) < Z ∧ Z ≤ W*(T*q^(r*b))) : j=b := by
  have apart {i k : ℕ} (lt : i < k) (hm : i ≡ k [MOD M])
      (ih : Z ≤ W*(T*q^(r*i))) (kh : T*q^(r*k) < Z) : False := by
    have step := hm.add_le_of_lt lt
    have h : W*(T*q^(r*i)) ≤ T*q^(r*k) := calc
      _ ≤ q^(r*M)*(T*q^(r*i)) := Nat.mul_le_mul_right _ room
      _ = T*q^(r*(i+M)) := by rw [Nat.mul_add, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right qp (Nat.mul_le_mul_left r step))
    exact (not_lt_of_ge (ih.trans h)) kh
  rcases lt_trichotomy j b with h | h | h
  · exact (apart h jb jw.2 bw.1).elim
  · exact h
  · exact (apart h jb.symm bw.2 jw.1).elim

/-- The real convexity window and the full ramified congruence recover
the integer exponent whenever q^(rM) reaches 2^(d-1). This includes
every case r ≥ d-1, even when q is 1 modulo high powers of d. -/
theorem two_prime_ramified_window_recovery {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      let M := d^((r*a-1)-(padicValNat d (q-1)+padicValNat d r))
      let Z := (U+V)^d
      let W := 2^(d-1)
      let A := fun j : ℕ => d^(r*a)*q^(r*j)
      let window := fun j : ℕ => A j < Z ∧ Z ≤ W*A j
      window b ∧ (W ≤ q^(r*M) → ∀ j : ℕ, window j →
        (q^(r*j) ≡ U^(d-1) [MOD U+V] ↔ j=b) ∧
        (q^(r*j) ≡ V^(d-1) [MOD U+V] ↔ j=b)) ∧
      (d-1 ≤ r*M → W ≤ q^(r*M)) ∧ (d-1 ≤ r → W ≤ q^(r*M)) := by
  obtain ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,period⟩ :=
    two_prime_ramified_exponent_period up vp co dp od dg rg eq card dl
  let M := d^((r*a-1)-(padicValNat d (q-1)+padicValNat d r))
  have actual : U^d+V^d = d^(r*a)*q^(r*b) := by
    rw [eq,cf,mul_pow,←pow_mul,←pow_mul,mul_comm a r,mul_comm b r]
  have win := positive_power_sum_window up vp (by omega : 2 ≤ d)
  rw [actual] at win
  have suff (h : d-1 ≤ r*M) : 2^(d-1) ≤ q^(r*M) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_le_pow_left qq.two_le _)
  refine ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,win,?_,suff,?_⟩
  · intro room j jw
    have test : j ≡ b [MOD M] ↔ j=b :=
      ⟨fun jb => exponent_unique_in_height_window qq.pos room jb jw win,fun e => e ▸ Nat.ModEq.rfl⟩
    exact ⟨(period j).1.trans test,(period j).2.trans test⟩
  · intro h
    have mp : 0 < M := pow_pos dp.pos _
    exact suff (h.trans (by simpa using Nat.mul_le_mul_left r mp))

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem two_prime_factorization_unique {d q t a b A B : ℕ}
    (dp : d.Prime) (qp : q.Prime) (tp : t.Prime) (dq : d≠q) (dt : d≠t)
    (bp : 0<b) (eq : d^a*q^b=d^A*t^B) : q=t ∧ a=A ∧ b=B := by
  have qprod : q ∣ d^A*t^B := eq ▸ (dvd_mul_of_dvd_right (dvd_pow_self q bp.ne') _)
  have qt : q=t := by
    rcases qp.dvd_mul.mp qprod with hd|ht
    · exact (dq ((Nat.prime_dvd_prime_iff_eq qp dp).mp (qp.dvd_of_dvd_pow hd)).symm).elim
    · exact (Nat.prime_dvd_prime_iff_eq qp tp).mp (qp.dvd_of_dvd_pow ht)
  subst t
  have index := congrArg (fun n : ℕ => n.factorization d) eq
  have aa : a=A := by
    simpa [Nat.factorization_mul (pow_ne_zero _ dp.ne_zero) (pow_ne_zero _ qp.ne_zero),
      dp.factorization_pow, qp.factorization_pow, Finsupp.single_apply, dq, dq.symm] using index
  subst A
  have bb := Nat.eq_of_mul_eq_mul_left (pow_pos dp.pos a) eq
  exact ⟨rfl,rfl,pow_right_injective₀ qp.pos qp.ne_one bb⟩

/-- Both coordinate residues select the exact same exponent class.
Inside the indicated height window this class has at most one candidate. -/
theorem ramified_common_recovery {U V C d k q a b : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (dg : 3≤d) (kg : 3≤k) (eq : U^d+V^d=C^k)
    (dp : d.Prime) (card : C.primeFactors.card=2) (dl : d∣U+V)
    (qp : q.Prime) (dq : d≠q) (bp : 0<b) (fac : C=d^a*q^b) :
    let s := padicValNat d (q-1)
    let H := (d-1)*a
    let M := d^((k*a-1)-(s+padicValNat d k))
    let F (T : ℕ) := T^(d-1)
    s*b<H ∧ (¬d∣k → ¬d^2∣q-1 → H ≤ s*M) ∧ ∀ T∈[U,V],
      (F T-1)/d ≡ k*b*((q-1)/d) [MOD d] ∧
      (¬d∣k → ¬d^2∣q-1 → ∀ j : ℕ, (F T-1)/d ≡ k*j*((q-1)/d) [MOD d] → j ≡ b [MOD d]) ∧
      ∀ j : ℕ, (q^(k*j) ≡ F T [MOD U+V] ↔ j ≡ b [MOD M]) ∧
        (H ≤ s*M → s*j<H → (q^(k*j) ≡ F T [MOD U+V] ↔ j=b)) := by
  obtain ⟨Q,A,B,Qp,dQ,_,_,cf,_,_,du,dv,uniq⟩ := two_prime_ramified_exponent_digit up vp co dp od dg kg eq card dl
  obtain ⟨rfl,rfl,rfl⟩ := two_prime_factorization_unique dp qp Qp dq dQ bp (fac.symm.trans cf)
  obtain ⟨Q,A,B,Qp,dQ,_,_,cf,_,_,per⟩ := two_prime_ramified_exponent_period up vp co dp od dg kg eq card dl
  obtain ⟨rfl,rfl,rfl⟩ := two_prime_factorization_unique dp qp Qp dq dQ bp (fac.symm.trans cf)
  obtain ⟨Q,A,B,Qp,dQ,_,_,cf,_,_,height,recov,room⟩ := two_prime_ramified_integer_recovery up vp co dp od dg kg eq card dl
  obtain ⟨rfl,rfl,rfl⟩ := two_prime_factorization_unique dp qp Qp dq dQ bp (fac.symm.trans cf)
  refine ⟨height,room,?_⟩
  intro T mem
  rcases (by simpa using mem : T=U ∨ T=V) with rfl|rfl
  · exact ⟨du,uniq,fun j => ⟨(per j).1,fun h hj => (recov h j hj).1⟩⟩
  · exact ⟨dv,fun dr dq2 j hj => uniq dr dq2 j ((du.trans dv.symm).trans hj),
      fun j => ⟨(per j).2,fun h hj => (recov h j hj).2⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.ChordSupport

/-- Above the largest prime of the common odd index there is an output prime
whose Fermat difference is divisible by the entire output power of that prime. -/
theorem largest_index_prime_forces_fermat_divisor {z x d C r p : ℕ}
    (xp : 0<x) (xz : x<z) (co : z.Coprime x) (od : Odd d)
    (pp : p.Prime) (pd : p∣d) (largest : ∀ s, s.Prime → s∣d → s≤p)
    (rg : 3≤r) (eq : z^d+x^d=C^r) :
    ∃ q : ℕ, q.Prime ∧ q∣C ∧ 2*p∣q-1 ∧ p<q ∧ ¬q∣d ∧ q^r∣z^(q-1)-x^(q-1) := by
  have zp : 0<z := by omega
  have op := pp.odd_of_ne_two (fun e => od.not_two_dvd_nat (e ▸ pd))
  have pg : 3≤p := by have := pp.two_le; obtain ⟨k,hk⟩:=op; omega
  let u := z^(d/p)
  let v := x^(d/p)
  have hc : u.Coprime v := (co.pow_left _).pow_right _
  have he : u^p+v^p=C^r := by
    simp only [u,v,←pow_mul,Nat.div_mul_cancel pd]
    exact eq
  obtain ⟨q,qq,qc,fresh⟩ := BealLayers.LocalGlobal.OddPrimeFacts.exists_new_prime
    (pow_pos zp _) (pow_pos xp _) hc op pg (by omega) he
  have qsum : q∣C^r := dvd_pow qc (by omega)
  have residue : 2*p∣q-1 := by
    simpa using BealLayers.LocalGlobal.OddPrimeFacts.new_prime_congruence (k:=0) pp op qq hc
      (by simpa only [Nat.zero_add,pow_one,he] using qsum)
      (by simpa only [pow_zero,pow_one] using fresh)
  have qm : 0<q-1 := by have := qq.one_lt; omega
  have pq : p<q := by have := Nat.le_of_dvd qm residue; omega
  have nd : ¬q∣d := fun h => pq.not_ge (largest q qq h)
  refine ⟨q,qq,qc,residue,pq,nd,?_⟩
  have ord := fermat_sum_valuation xz co od qq (eq ▸ qsum)
  rw [if_neg (by omega : q≠2),Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at ord
  have gain := (qq.pow_dvd_iff_le_factorization (show z^d+x^d≠0 by positivity)).mp
    (eq ▸ pow_dvd_pow_of_dvd qc r)
  rw [ord] at gain
  exact (qq.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left xz qm.ne')).ne').mpr gain

/-- The largest-index prime and its supporting Fermat prime can be chosen together. -/
theorem exists_largest_index_fermat_divisor {z x d C r : ℕ} (xp : 0<x) (xz : x<z)
    (co : z.Coprime x) (od : Odd d) (dg : 3≤d) (rg : 3≤r) (eq : z^d+x^d=C^r) :
    ∃ p q : ℕ, p.Prime ∧ p∣d ∧ (∀ s, s.Prime → s∣d → s≤p) ∧
      q.Prime ∧ q∣C ∧ 2*p∣q-1 ∧ p<q ∧ ¬q∣d ∧ q^r∣z^(q-1)-x^(q-1) := by
  obtain ⟨s,ss,sd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have nonempty : d.primeFactors.Nonempty := ⟨s,ss.mem_primeFactors sd od.pos.ne'⟩
  let p := d.primeFactors.max' nonempty
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp (d.primeFactors.max'_mem nonempty)
  have largest (t : ℕ) (tp : t.Prime) (td : t∣d) : t≤p :=
    d.primeFactors.le_max' t (tp.mem_primeFactors td od.pos.ne')
  obtain ⟨q,hq⟩ := largest_index_prime_forces_fermat_divisor xp xz co od pp pd largest rg eq
  exact ⟨p,q,pp,pd,largest,hq⟩

end BealLayers.ChordSupport

namespace BealLayers.LocalGlobal

/-- The odd cofactor evaluated modulo any divisor of the linear factor. -/
theorem odd_cofactor_linear_residue {X Y d m : ℕ} (lp : 0<X+Y) (od : Odd d)
    (ml : m∣X+Y) : (X^d+Y^d)/(X+Y) ≡ d*X^(d-1) [MOD m] := by
  let Q := (X^d+Y^d)/(X+Y)
  have geom := geom_sum₂_mul (X:ℤ) (-(Y:ℤ)) d
  rw [od.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at geom
  have fac : Q*(X+Y)=X^d+Y^d := Nat.div_mul_cancel (od.nat_add_dvd_pow_add_pow _ _)
  have polynomial : (Q:ℤ) = ∑ i ∈ Finset.range d, (X:ℤ)^i*(-(Y:ℤ))^(d-1-i) := by
    apply mul_right_cancel₀ (show (X:ℤ)+Y≠0 by exact_mod_cast lp.ne')
    rw [geom]
    exact_mod_cast fac
  have image := congrArg (Int.castRingHom (ZMod m)) polynomial
  rw [RingHom.map_geom_sum₂] at image
  simp only [map_neg,map_natCast] at image
  have lin := (ZMod.natCast_eq_zero_iff _ _).mpr ml
  rw [Nat.cast_add] at lin
  have same : -(Y:ZMod m)=(X:ZMod m) := by linear_combination -lin
  rw [same,geom_sum₂_self] at image
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_mul,Nat.cast_pow] using image

private theorem odd_square_dyadic {x : ℕ} (ox : Odd x) : x^2 ≡ 1 [MOD 8] := by
  obtain ⟨k,rfl⟩:=ox
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact (by decide : ∀ t : ZMod 8, (2*t+1)^2=1) _

/-- The entire cofactor is the odd index modulo eight at a primitive dyadic linear factor. -/
theorem dyadic_odd_cofactor {X Y d : ℕ} (xp : 0<X) (co : X.Coprime Y) (od : Odd d)
    (dy : 8∣X+Y) : (X^d+Y^d)/(X+Y) ≡ d [MOD 8] := by
  have ox : Odd X := by
    apply Nat.not_even_iff_odd.mp
    intro hx
    have tx := even_iff_two_dvd.mp hx
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) tx
      ((Nat.dvd_add_right tx).mp ((by decide : 2∣8).trans dy))) co
  have sq := odd_square_dyadic ox
  obtain ⟨k,hk⟩:=od
  have ev : d-1=2*k := by omega
  have unity : X^(d-1) ≡ 1 [MOD 8] := by simpa [ev,pow_mul] using sq.pow k
  exact (odd_cofactor_linear_residue (by omega) ⟨k,hk⟩ dy).trans
    (by simpa only [mul_one] using unity.mul_left d)

private theorem odd_square_residue_one {u d : ℕ} (od : Odd d) (sq : u^2 ≡ d [MOD 8]) :
    d ≡ 1 [MOD 8] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hit := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sq
  obtain ⟨k,hk⟩:=od
  rw [hk] at hit ⊢
  push_cast at hit ⊢
  exact (by decide : ∀ t k : ZMod 8, t^2=2*k+1 → 2*k+1=1) _ _ hit

/-- At an unramified prime index, a dyadic linear factor and an even output exponent
force the common index into the residue class one modulo eight. -/
theorem dyadic_even_output_index_one {X Y C d r : ℕ} (xp : 0<X) (yp : 0<Y)
    (co : X.Coprime Y) (dp : d.Prime) (od : Odd d) (dy : 8∣X+Y) (nd : ¬d∣X+Y)
    (er : Even r) (eq : X^d+Y^d=C^r) : d ≡ 1 [MOD 8] := by
  have xn:=pow_pos xp d
  have yn:=pow_pos yp d
  have rp : 0<r := by
    by_contra! h
    have rz : r=0 := by omega
    rw [rz,pow_zero] at eq
    omega
  have cp : 0<C := by
    by_contra! h
    have cz : C=0 := by omega
    rw [cz,zero_pow rp.ne'] at eq
    omega
  obtain ⟨w,t,_,fac,_,_⟩:=squarefree_index_exact_split xp co od dp.squarefree cp rp eq
  have gcd := (dp.coprime_iff_not_dvd.mpr nd).symm.gcd_eq_one
  rw [gcd,one_mul] at fac
  have quotient := dyadic_odd_cofactor xp co od dy
  rw [fac,Nat.mul_div_cancel_left _ (by omega : 0<X+Y)] at quotient
  obtain ⟨k,hk⟩:=er
  rw [show r=k*2 by omega,pow_mul] at quotient
  exact odd_square_residue_one od quotient

theorem dyadic_prime_power_residue {X Y d q e : ℕ} (xp : 0<X) (co : X.Coprime Y)
    (od : Odd d) (dy : 8∣X+Y) (oq : Odd q) (other : ¬ d ≡ 1 [MOD 8])
    (fac : (X^d+Y^d)/(X+Y) = q^e) : Odd e ∧ q ≡ d [MOD 8] := by
  have hit := dyadic_odd_cofactor xp co od dy
  rw [fac] at hit
  have oe : Odd e := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    rw [show e=k*2 by omega,pow_mul] at hit
    exact other (odd_square_residue_one od hit)
  obtain ⟨k,hk⟩ := oe
  refine ⟨⟨k,hk⟩,?_⟩
  have same : q^e ≡ q [MOD 8] := by
    rw [hk,pow_succ,pow_mul]
    simpa using ((odd_square_dyadic oq).pow k).mul_right q
  exact same.symm.trans hit

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem unit_factor_of_three_power {A n : ℕ} (dv : A ∣ 3^n)
    (nd : ¬3 ∣ A) : A=1 := by
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dv
  by_cases kz : k=0
  · simpa [kz] using eq
  · exact (nd (eq ▸ dvd_pow_self 3 kz)).elim

private theorem cubic_ramified_ordered {U V t W : ℕ} (up : 0 < U) (uv : U ≤ V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t) :
    U^3+V^3 ≠ 3*(U+V)*W^2 := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le uv
  let K := 3^(t-1)
  have lk : U+(U+D)=3*K := by
    rw [lf, show 3*K=3^((t-1)+1) by dsimp [K]; rw [pow_succ']]
    congr 1
    omega
  have kg : 3 ≤ K := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 3)
      (by omega : 1 ≤ t-1))
  have nD : ¬3 ∣ D := by
    intro hd
    have s2 : 3 ∣ 2*U := by
      have hsum : 3 ∣ U+(U+D) := ⟨K,lk⟩
      obtain ⟨s,hs⟩ := hsum
      obtain ⟨v,hv⟩ := hd
      omega
    have du := (Nat.prime_three.dvd_mul.mp s2).resolve_left (by decide : ¬3 ∣ 2)
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) du (dvd_add du hd)) co
  intro eq
  have quad : U^2+(U+D)^2=U*(U+D)+3*W^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < U+(U+D) by omega)
    nlinarith only [eq]
  have sep : (2*W)^2=D^2+3*K^2 := by
    have sq := congrArg (fun n : ℕ => n^2) lk
    change (U+(U+D))^2=(3*K)^2 at sq
    nlinarith only [sq,quad]
  have dw : D < 2*W := by
    by_contra! le
    have bound := Nat.pow_le_pow_left le 2
    have pos : 0<K^2 := pow_pos (by omega) _
    omega
  let A := 2*W-D
  have ar : A+D=2*W := Nat.sub_add_cancel dw.le
  have fa : A*(2*W+D) = 3*K^2 := by
    have h := congrArg (fun x : ℕ => x*(2*W+D)) ar
    change (A+D)*(2*W+D)=(2*W)*(2*W+D) at h
    nlinarith only [h,sep]
  have pp : A*(2*W+D) = 3^((t-1)*2+1) := by
    rw [fa, pow_succ' 3 ((t-1)*2), pow_mul]
  have fa1 : A=1 := by
    by_cases ha : 3 ∣ A
    · have nb : ¬3 ∣ 2*W+D := by
        intro hb
        have h2 : 3 ∣ 2*D := by
          obtain ⟨x,hx⟩ := ha
          obtain ⟨y,hy⟩ := hb
          omega
        exact nD ((Nat.prime_three.dvd_mul.mp h2).resolve_left (by decide))
      have one := unit_factor_of_three_power (pp ▸ dvd_mul_left _ _) nb
      omega
    · exact unit_factor_of_three_power (pp ▸ dvd_mul_right _ _) ha
  rw [fa1, one_mul] at fa
  have gap : 2*D+1=3*K^2 := by omega
  have growth := Nat.mul_le_mul_right K kg
  nlinarith only [growth, gap, lk, up, kg]

/-- A primitive positive cubic sum with linear factor 3^t, t at least two,
has a cyclotomic quotient that cannot be three times a square. -/
theorem cubic_ramified_no_square {U V t W : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t) :
    U^3+V^3 ≠ 3*(U+V)*W^2 := by
  rcases le_total U V with h | h
  · exact cubic_ramified_ordered up h co tg lf
  · simpa only [add_comm V U, add_comm (V^3) (U^3)] using
      cubic_ramified_ordered (W:=W) vp h co.symm tg (by simpa only [add_comm V U] using lf)

/-- The only positive primitive square case on the entire 3-power line is
the unordered pair 1, 2 at its first level. -/
theorem cubic_ramified_square_iff {U V t W : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (lf : U+V=3^t) :
    U^3+V^3=3*(U+V)*W^2 ↔ t=1 ∧ W=1 ∧
      ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)) := by
  constructor
  · intro eq
    have small : t < 2 := by
      by_contra! large
      exact cubic_ramified_no_square up vp co large lf eq
    have first : t=1 := by
      by_contra h
      have zero : t=0 := by omega
      simp [zero] at lf
      omega
    have three : U+V=3 := by simpa [first] using lf
    have pair : (U=1 ∧ V=2) ∨ (U=2 ∧ V=1) := by omega
    refine ⟨first,?_,pair⟩
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at eq <;> nlinarith
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> decide

/-- On every level t at least two the cubic sum itself is never a square.
Here the output can have any number of distinct prime divisors. -/
theorem cubic_three_power_line_not_square {U V t W : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t) : U^3+V^3 ≠ W^2 := by
  intro eq
  have wp : 0 < W := by
    by_contra! h
    have h0 : W=0 := by omega
    simp [h0] at eq
    omega
  have dl : 3 ∣ U+V := lf ▸ dvd_pow_self 3 (by omega)
  obtain ⟨_,z,_,fac,_,_⟩ := squarefree_index_exact_split up co (by decide : Odd 3)
    Nat.prime_three.squarefree wp (by decide : 0 < 2) eq
  apply cubic_ramified_no_square (W:=z) up vp co tg lf
  simpa only [Nat.gcd_eq_right dl, mul_assoc, mul_left_comm, mul_comm] using fac

/-- The residual exponent in any ramified cubic factorization of this
type is odd. This also applies when the complementary base is composite. -/
theorem cubic_ramified_odd_product {U V t q r b : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t)
    (eq : U^3+V^3=3*(U+V)*q^(r*b)) : Odd r ∧ Odd b := by
  apply Nat.odd_mul.mp
  by_contra ne
  obtain ⟨w,hw⟩ := Nat.not_odd_iff_even.mp ne
  apply cubic_ramified_no_square (W:=q^w) up vp co tg lf
  simpa only [hw, pow_add, pow_two] using eq

/-- If 3 divides the linear factor of a primitive cubic sum supported on
two output primes, the output exponent and complementary prime exponent
are both odd. -/
theorem two_prime_cubic_ramified_odd {U V C r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (rg : 3 ≤ r) (eq : U^3+V^3=C^r)
    (card : C.primeFactors.card=2) (dl : 3 ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ 3≠q ∧ 0<a ∧ 0<b ∧ C=3^a*q^b ∧
      U+V=3^(r*a-1) ∧ 6 ∣ q-1 ∧ Odd r ∧ Odd b := by
  obtain ⟨p,q,a,b,pp,qq,pq,ap,bp,cf,lw,qu,qm⟩ := two_prime_odd_layer
    up vp co Nat.prime_three (by decide : Odd 3) (by decide) rg eq card
  rw [Nat.gcd_eq_right dl] at lw qu
  have dd : 3 ∣ p^(r*a) := lw ▸ dvd_mul_left _ _
  have pd := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow dd)
  subst p
  have ra : 3 ≤ r*a := rg.trans (by simpa using Nat.mul_le_mul_left r ap)
  have lf : U+V=3^(r*a-1) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0<3)
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r*a)]
  have fac : U^3+V^3=3*(U+V)*q^(r*b) := by
    calc
      _ = ((U^3+V^3)/(U+V))*(U+V) :=
        (Nat.div_mul_cancel ((by decide : Odd 3).nat_add_dvd_pow_add_pow _ _)).symm
      _ = _ := by rw [qu]; ring
  exact ⟨q,a,b,qq,pq,ap,bp,cf,lf,qm,cubic_ramified_odd_product up vp co (by omega) lf fac⟩

end BealLayers.LocalGlobal

namespace BealLayers.QuinticCubes

abbrev E := QuadraticAlgebra ℤ (-1) (-1)

theorem eis_norm (z : E) : z.norm=z.re^2-z.re*z.im+z.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

theorem eis_norm_nonneg (z : E) : 0≤z.norm := by
  rw [eis_norm]; nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.re,sq_nonneg z.im]

theorem eis_norm_pos {z : E} (hz : z≠0) : 0<z.norm := by
  apply lt_of_le_of_ne (eis_norm_nonneg _)
  intro e
  rw [eis_norm] at e
  apply hz
  ext <;> simp <;> nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.re,sq_nonneg z.im]

private def normNat (z : E) := z.norm.natAbs
private theorem normNat_cast (z : E) : (normNat z:ℤ)=z.norm :=
  Int.natAbs_of_nonneg (eis_norm_nonneg _)
private theorem normNat_mul (x y : E) : normNat (x*y)=normNat x*normNat y := by
  simp [normNat,map_mul,Int.natAbs_mul]

private def quo (x y : E) : E :=
  ⟨round (((x*star y).re:ℚ)/y.norm),round (((x*star y).im:ℚ)/y.norm)⟩
private def rem (x y : E) := x-y*quo x y

private theorem round_bound (a b : ℤ) (hb : 0<b) :
    4*(a-b*round ((a:ℚ)/b))^2 ≤ b^2 := by
  let q := round ((a:ℚ)/b)
  have pos : (0:ℚ)<b := by exact_mod_cast hb
  obtain ⟨lo,hi⟩ := abs_le.mp (abs_sub_round ((a:ℚ)/b))
  have hh := (div_le_iff₀ pos).mp (show (a:ℚ)/b ≤ q+1/2 by dsimp [q]; linarith)
  have hl := (le_div_iff₀ pos).mp (show (q:ℚ)-1/2 ≤ a/b by dsimp [q]; linarith)
  have sq := mul_nonneg (show (0:ℚ)≤b+2*(a-b*q) by linarith)
    (show (0:ℚ)≤b-2*(a-b*q) by linarith)
  change 4*(a-b*q)^2≤b^2
  exact_mod_cast (show (4:ℚ)*((a:ℚ)-b*q)^2≤b^2 by nlinarith)

private theorem rem_small (x y : E) (hy : y≠0) : normNat (rem x y)<normNat y := by
  have yp := eis_norm_pos hy
  let z := x*star y
  let r := z.re-y.norm*(quo x y).re
  let s := z.im-y.norm*(quo x y).im
  have rr : 4*r^2≤y.norm^2 := round_bound z.re y.norm yp
  have ss : 4*s^2≤y.norm^2 := round_bound z.im y.norm yp
  have rp : rem x y*star y=z-algebraMap ℤ E y.norm*quo x y := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp only [rem,z]; ring
  have np : (rem x y).norm*y.norm=r^2-r*s+s^2 := by
    rw [← QuadraticAlgebra.norm_star y, ←map_mul,rp,eis_norm]
    dsimp only [r,s]
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_eq]
  have strict : (rem x y).norm<y.norm := by
    by_contra! h
    have mul := mul_le_mul_of_nonneg_right h yp.le
    nlinarith [sq_nonneg (r+s),sq_pos_of_pos yp]
  exact_mod_cast (show (normNat (rem x y):ℤ)<normNat y by simpa [normNat_cast] using strict)

instance eisEuclideanDomain : EuclideanDomain E :=
  { (inferInstance : CommRing E), (inferInstance : Nontrivial E) with
    quotient := quo
    remainder := rem
    quotient_zero := by intro a; ext <;> simp [quo]
    quotient_mul_add_remainder_eq := by intro a b; dsimp [rem]; ring
    r := fun x y => normNat x < normNat y
    r_wellFounded := (measure normNat).wf
    remainder_lt := rem_small
    mul_left_not_lt := by
      intro x y hy
      change ¬ normNat (x*y)<normNat x
      rw [normNat_mul]
      apply not_lt_of_ge (Nat.le_mul_of_pos_right _ ?_)
      have h := eis_norm_pos hy
      exact_mod_cast (show (0:ℤ)<normNat y by rwa [normNat_cast]) }

theorem eis_unit_six (u : Eˣ) : (u:E)^6=1 := by
  let z : E := u
  have hn : IsUnit z.norm := u.isUnit.map QuadraticAlgebra.norm
  have e : z.norm=1 := by
    rcases Int.isUnit_iff.mp hn with h | h
    · exact h
    · have := eis_norm_nonneg z; omega
  have nn := eis_norm z
  have bz : -1≤z.im ∧ z.im≤1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (2*z.re-z.im)]
  have ar : -1≤z.re ∧ z.re≤1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (2*z.im-z.re)]
  change z^6=1
  generalize hz : z=zz at *
  obtain ⟨r,i⟩ := zz
  change (-1 ≤ i ∧ i ≤ 1) at bz
  change (-1 ≤ r ∧ r ≤ 1) at ar
  change _=r^2-r*i+i^2 at nn
  rw [e] at nn
  obtain ⟨r0,r1⟩ := ar
  obtain ⟨i0,i1⟩ := bz
  interval_cases r <;> interval_cases i <;> first | decide | norm_num at nn

theorem eis_fifth_root {A B : E} (cop : IsRelPrime A B) {v : E} (eq : A*B=v^5) :
    ∃ w : E, A=w^5 := by
  letI := UniqueFactorizationMonoid.toGCDMonoid E
  obtain ⟨w,e,he⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cop) eq
  refine ⟨w*(e:E)^5,?_⟩
  have six := eis_unit_six e
  have p25 : (e:E)^25=e := by
    rw [show (25:ℕ)=6*4+1 by decide,pow_succ,pow_mul,six,one_pow,one_mul]
  rw [mul_pow,←pow_mul,show (5*5:ℕ)=25 by decide,p25]
  exact he.symm

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

private def ramifiedResidue (z : E) : ZMod 3 := z.re + (z.im : ZMod 3)

private theorem ramifiedResidue_mul (u v : E) :
    ramifiedResidue (u*v)=ramifiedResidue u * ramifiedResidue v := by
  simp only [ramifiedResidue,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  push_cast
  have three : (3:ZMod 3)=0 := by decide
  linear_combination (norm := (ring_nf; simp [three]))

private theorem ramifiedResidue_pow (z : E) (n : ℕ) :
    ramifiedResidue (z^n)=(ramifiedResidue z)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; decide
  | succ n ih => rw [pow_succ,pow_succ,ramifiedResidue_mul,ih]

/-- The integral quotient of the imaginary coordinate in a positive power
reduces to the formal derivative at the repeated root of the Eisenstein
polynomial in characteristic three. -/
theorem eis_im_power_residue (z : E) (n : ℕ) :
    ∃ s : ℤ, (z^(n+1)).im = z.im*s ∧
      (s:ZMod 3) = (n+1:ℕ) * ((z.re:ZMod 3)+z.im)^n := by
  induction n with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨s,im,modu⟩:=ih
    refine ⟨(z^(n+1)).re+(z.re-z.im)*s,?_,?_⟩
    · rw [pow_succ z (n+1),QuadraticAlgebra.im_mul,im]
      ring
    · have red := ramifiedResidue_pow z (n+1)
      unfold ramifiedResidue at red
      rw [im] at red
      push_cast at red modu ⊢
      let c : ZMod 3 := (z.re:ZMod 3)+z.im
      change (s:ZMod 3)=((n:ZMod 3)+1)*c^n at modu
      change ((z^(n+1)).re:ZMod 3)+(z.im:ZMod 3)*s=c^(n+1) at red
      change ((z^(n+1)).re:ZMod 3)+((z.re:ZMod 3)-z.im)*s=(((n:ZMod 3)+1)+1)*c^(n+1)
      rw [pow_succ c n] at red ⊢
      have three : (3:ZMod 3)=0 := by decide
      dsimp [c] at red modu ⊢
      linear_combination (norm := (ring_nf; try simp [three])) red + ((z.re:ZMod 3)+z.im)*modu

theorem eis_three_pow_dvd_im_pow_iff (z : E) {n : ℕ} (hn : ¬3∣n)
    (hz : ¬(3:ℤ)∣z.norm) (k : ℕ) : ((3:ℤ)^k∣(z^n).im) ↔ ((3:ℤ)^k∣z.im) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by rintro rfl; simp at hn)
  obtain ⟨s,im,red⟩:=eis_im_power_residue z j
  have nz : ((z.re:ZMod 3)+z.im) ≠ 0 := by
    intro e
    apply hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [eis_norm]
    push_cast
    have three : (3:ZMod 3)=0 := by decide
    linear_combination (norm := (ring_nf; simp [three])) ((z.re:ZMod 3)+z.im)*e
  have nr := mt (ZMod.natCast_eq_zero_iff (j+1) 3).mp hn
  have clean : ¬(3:ℤ)∣s := by
    intro dv
    have sm := (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mpr dv
    exact (mul_ne_zero nr (pow_ne_zero _ nz)) (red.symm.trans sm)
  have prime3 : Prime (3:ℤ) := by norm_num
  have cop : IsCoprime ((3:ℤ)^k) s := (prime3.coprime_iff_not_dvd.mpr clean).pow_left
  rw [im]
  exact ⟨cop.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h s⟩

/-- If the power has imaginary coordinate of absolute value three to the t,
then the root's imaginary coordinate has exactly three-adic order t. -/
theorem eis_im_three_order_of_power (z : E) {n t : ℕ} (hn : ¬3∣n)
    (hz : ¬(3:ℤ)∣z.norm) (im : (z^n).im.natAbs=3^t) :
    padicValNat 3 z.im.natAbs=t := by
  have orders (k : ℕ) : 3^k∣z.im.natAbs ↔ k≤t := by
    have trans : 3^k∣(z^n).im.natAbs ↔ 3^k∣z.im.natAbs := by
      simpa only [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,show (3:ℤ).natAbs=3 by rfl]
        using eis_three_pow_dvd_im_pow_iff z hn hz k
    rw [im,Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)] at trans
    exact trans.symm
  have nn : z.im.natAbs≠0 := by
    intro e
    have := (orders (t+1)).mp (e ▸ dvd_zero _)
    omega
  apply Nat.le_antisymm
  · exact (orders _).mp ((padicValNat_dvd_iff_le nn).mpr le_rfl)
  · exact (padicValNat_dvd_iff_le nn).mp ((orders _).mpr le_rfl)

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def quad (a d : ℕ) := 3*a^2+3*a*d+d^2

private theorem split_coprime {U V b : ℕ} (h : U.Coprime V) (eq : U*V=b^5) :
    ∃ u v : ℕ, U=u^5 ∧ V=v^5 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.gcd_eq_one) eq
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.symm.gcd_eq_one)
    ((mul_comm ..).trans eq)
  exact ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (5:ℕ)≠0)).mp (by rw [mul_pow,←hu,←hv,eq])⟩

theorem split_cube_fifth {a b c : ℕ} (hb : 0<b) (hac : a.Coprime c) (eqn : a^3+b^5=c^3) :
    ∃ d u v : ℕ, 0<d ∧ 0<u ∧ 0<v ∧ c=a+d ∧ a.Coprime d ∧ u.Coprime v ∧
     ((¬3∣d ∧ d=u^5 ∧ quad a d=v^5 ∧ d.Coprime (quad a d) ∧ b=u*v) ∨
      (3∣d ∧ d=81*u^5 ∧ quad a d=3*v^5 ∧ ¬3∣v ∧ b=3*u*v)) := by
  have lt : a<c := by
    by_contra! he
    have le := Nat.pow_le_pow_left he 3
    have bp : 0<b^5 := by positivity
    omega
  let d := c-a
  have hd : 0<d := Nat.sub_pos_of_lt lt
  have ca : c=a+d := by dsimp [d]; omega
  have ad : a.Coprime d := by
    by_contra h
    obtain ⟨p,hp,pa,pd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pa,ca ▸ dvd_add pa pd⟩) hac
  have Fpos : 0<quad a d := by dsimp [quad]; positivity
  have hfac : d*quad a d=b^5 := by dsimp [quad]; rw [ca] at eqn; nlinarith
  by_cases h : 3∣d
  · obtain ⟨j,hj⟩ := h
    let F := a^2+3*a*j+3*j^2
    have F3 : quad a d=3*F := by dsimp [F,quad]; rw [hj]; ring
    have no3a : ¬3∣a := fun e =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) e ⟨j,hj⟩) ad
    have no3F : ¬3∣F := by
      intro Fd
      have rem : 3∣3*a*j+3*j^2 := ⟨a*j+j^2,by ring⟩
      exact no3a (Nat.prime_three.dvd_of_dvd_pow
        ((Nat.dvd_add_left rem).mp (by simpa [F,add_assoc] using Fd)))
    have df : (3*d).Coprime F := by
      by_contra! n
      obtain ⟨p,hp,pd,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
      rcases hp.dvd_mul.mp pd with p3 | pd
      · exact no3F (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3) ▸ pf)
      rw [hj] at pd
      rcases hp.dvd_mul.mp pd with p3 | pj
      · exact no3F (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3) ▸ pf)
      have rem : p ∣ 3*a*j+3*j^2 :=
        dvd_add (dvd_mul_of_dvd_right pj _) (dvd_mul_of_dvd_right (dvd_pow pj (by decide)) _)
      have pa := hp.dvd_of_dvd_pow ((Nat.dvd_add_left rem).mp (by simpa [F,add_assoc] using pf))
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt pa (hj ▸ dvd_mul_of_dvd_right pj _)) ad
    have fac : (3*d)*F=b^5 := by rw [F3] at hfac; nlinarith only [hfac]
    obtain ⟨U,v,hU,hv,bv⟩ := split_coprime df fac
    have dU : 3 ∣ U := Nat.prime_three.dvd_of_dvd_pow
      (show 3 ∣ U^5 by rw [←hU]; exact dvd_mul_right _ _)
    obtain ⟨u,hu⟩ := dU
    rw [hu] at hU bv
    have dval : d=81*u^5 := by nlinarith only [hU]
    have uv : u.Coprime v := by
      by_contra hh
      obtain ⟨p,hp,pu,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      exact ((Nat.Prime.not_coprime_iff_dvd).mpr ⟨p,hp,
          hU ▸ dvd_pow (dvd_mul_of_dvd_right pu 3) (by decide),
          hv ▸ dvd_pow pv (by decide)⟩) df
    exact ⟨d,u,v,hd,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
      ca,ad,uv,Or.inr ⟨⟨j,hj⟩,dval,F3.trans (by rw [hv]),fun e => no3F (hv ▸ dvd_pow e (by decide)),bv⟩⟩
  · have df : d.Coprime (quad a d) := by
      by_contra n
      obtain ⟨p,hp,pd,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
      have rem : p∣3*a*d+d^2 := dvd_add (dvd_mul_of_dvd_right pd _) (dvd_pow pd (by decide))
      have pa := (Nat.dvd_add_left rem).mp (by simpa [quad,add_assoc] using pf)
      rcases hp.dvd_mul.mp pa with p3|pa
      · exact h (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3) ▸ pd)
      · exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow pa) pd) ad
    obtain ⟨u,v,hu,hv,bv⟩ := split_coprime df hfac
    have uv : u.Coprime v := by
      by_contra n
      obtain ⟨p,hp,pu,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hu ▸ dvd_pow pu (by decide),hv ▸ dvd_pow pv (by decide)⟩) df
    exact ⟨d,u,v,hd,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
      ca,ad,uv,Or.inl ⟨h,hu,hv,df,bv⟩⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def tr (z : E) : ℤ := 2*z.re-z.im

theorem trace_power_five (z : E) :
    tr (z^5)=(tr z)^5-5*(tr z)^3*z.norm+5*(tr z)*z.norm^2 := by
  simp only [tr,eis_norm,pow_succ,pow_zero,one_mul,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]
  ring

/-- The symmetric quotient of the Fermat quintic and its cubic twist. -/
theorem rational_quintic_quotient {t v u q : ℚ} (hu : u≠0) (hq : q≠0)
    (e : t^5-5*t^3*v+5*t*v^2=q*u^5) :
    t≠0 ∧ 5*((2*v-t^2)/t^2)^2=1+4*q*(u/t)^5 := by
  have tn : t≠0 := by rintro rfl; simp_all
  refine ⟨tn,?_⟩
  field_simp [tn]
  linear_combination 4*e

/-- Five-fold contact with a quadratic graph on y²=5+20q x⁵ forces qx⁵=1. -/
theorem quintic_five_contact {x q a b c : ℚ} (qx : q≠0) (xn : x≠0)
    (h4 : a^2=100*q*x) (h3 : 2*a*b= -200*q*x^2)
    (h2 : b^2+2*a*c=200*q*x^3) (h0 : c^2=5+20*q*x^5) : q*x^5=1 := by
  have an : a≠0 := by rintro rfl; simp_all
  have ba : b= -a*x := by
    apply mul_left_cancel₀ an
    linear_combination (1/2)*h3+x*h4
  rw [ba] at h2
  have ca : 2*c=a*x^2 := by
    apply mul_left_cancel₀ an
    linear_combination h2-2*x^2*h4
  have final := congrArg (fun y : ℚ => y^2) ca
  linear_combination -(1/20)*final+(1/5)*h0-(x^4/20)*h4

def eisen (a d : ℕ) : E := ⟨-(a:ℤ),-(2*(a:ℤ)+d)⟩

theorem eins (a d : ℕ) :
    eisen a d+star (eisen a d)=(d:E) ∧ (eisen a d).norm=(quad a d:ℕ) ∧
      tr (eisen a d)=(d:ℤ) := by
  constructor
  · ext <;> simp [eisen,QuadraticAlgebra.re_add,QuadraticAlgebra.re_star] <;> ring
  · constructor
    · simp [eis_norm,eisen,quad]; ring
    · simp [tr,eisen]

theorem unramified_quintic_trace {a d u v : ℕ} (cop : d.Coprime (quad a d))
    (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ z : E, z^5=eisen a d ∧ z.norm=(v:ℤ) ∧ tr (z^5)=(u:ℤ)^5 := by
  obtain ⟨st,norm,trace⟩ := eins a d
  let A := eisen a d
  have eq : A*star A=(v:E)^5 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp only [A]
    rw [norm,hf]
    push_cast
    rfl
  have hcop : IsRelPrime A (star A) := by
    intro g g1 g2
    have den : g∣(d:E) := st ▸ dvd_add g1 g2
    have num : g∣(quad a d:E) := by
      rw [hf]; push_cast
      exact eq ▸ dvd_mul_of_dvd_left g1 (star A)
    exact (cop.cast (R:=E)).isUnit_of_dvd' den num
  obtain ⟨z,he⟩ := eis_fifth_root hcop eq
  have hn := congrArg QuadraticAlgebra.norm he
  have zn : z.norm=(v:ℤ) := by
    dsimp only [A] at hn
    rw [norm,hf,map_pow,Nat.cast_pow] at hn
    exact (show Odd 5 by decide : Odd 5).pow_injective hn.symm
  refine ⟨z,he.symm,zn,?_⟩
  rw [←he]
  exact trace.trans (by rw [hd,Nat.cast_pow])

theorem unramified_quintic_point {a d u v : ℕ} (ha : 0<a) (hu : 0<u)
    (cop : d.Coprime (quad a d)) (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ x y : ℚ, x≠0 ∧ x≠1 ∧ 5*y^2=1+4*x^5 := by
  obtain ⟨z,_,nv,tv⟩ := unramified_quintic_trace cop hd hf
  let t := tr z
  have id : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by
    rw [←tv,trace_power_five,nv]
  have e : (t:ℚ)^5-5*(t:ℚ)^3*v+5*(t:ℚ)*v^2=1*(u:ℚ)^5 := by
    rw [one_mul]; exact_mod_cast id
  have hp : (u:ℚ)≠0 := by exact_mod_cast hu.ne'
  obtain ⟨tn,p⟩ := rational_quintic_quotient hp one_ne_zero e
  refine ⟨(u:ℚ)/t,(2*(v:ℚ)-(t:ℚ)^2)/(t:ℚ)^2,div_ne_zero hp tn,?_,by simpa using p⟩
  intro h1
  have he := (div_eq_one_iff_eq tn).mp h1
  have tv : (t:ℤ)=(u:ℤ) := by exact_mod_cast he.symm
  rw [tv] at id
  have vp : 0<v := by
    by_contra! zo
    have ho : v=0 := by omega
    rw [ho] at hf
    simp [quad] at hf
    nlinarith [Nat.pow_pos ha (n:=2)]
  have relation : (5:ℤ)*u*v*(v-(u:ℤ)^2)=0 := by linear_combination id
  have vi : (v:ℤ)=(u:ℤ)^2 := sub_eq_zero.mp ((mul_eq_zero.mp relation).resolve_left (by positivity))
  have v_eq : v=u^2 := by exact_mod_cast vi
  rw [v_eq,←pow_mul] at hf
  dsimp [quad] at hf
  rw [hd] at hf
  nlinarith [Nat.pow_pos ha (n:=2)]

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem trace_in_ring (z : E) : algebraMap ℤ E (tr z)=z+star z := by
  change (⟨tr z,0⟩:E)=z+star z
  ext <;> simp [tr] <;> ring

theorem trace_norm_bound (z : E) : (tr z)^2 ≤ 4*z.norm := by
  rw [eis_norm]
  dsimp [tr]
  nlinarith [sq_nonneg z.im]

theorem trace_recurrence (z : E) (n : ℕ) :
    tr (z^(n+2))=tr z*tr (z^(n+1))-z.norm*tr (z^n) := by
  apply (QuadraticAlgebra.algebraMap_inj (R:=ℤ) (a:=-1) (b:=-1)).mp
  simp only [map_sub,map_mul,trace_in_ring,QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    star_mul,star_pow,pow_succ]
  ring

/-- Trace expansion at the norm divisor through order one, uniformly in
the exponent, with an integral remainder divisible by the square of the norm. -/
theorem trace_second_order (z : E) (n : ℕ) : ∃ k : ℤ,
    tr (z^(n+2))=(tr z)^(n+2)-(n+2:ℤ)*(tr z)^n*z.norm+k*z.norm^2 := by
  let P (n : ℕ) := ∃ k : ℤ, tr (z^(n+2))=(tr z)^(n+2)-(n+2:ℤ)*(tr z)^n*z.norm+k*z.norm^2
  suffices ∀ k, P k ∧ P (k+1) from (this n).1
  intro m
  induction m with
  | zero =>
    have e0 : tr (1:E)=2 := rfl
    have e2 := trace_recurrence z 0
    have e3 := trace_recurrence z 1
    simp only [zero_add,pow_zero,pow_one,e0] at e2 e3
    constructor <;> refine ⟨0,?_⟩
    · change tr (z^2)=_
      norm_num at e2 ⊢
      linear_combination e2
    · change tr (z^3)=_
      norm_num at e3 ⊢
      linear_combination e3+(tr z)*e2
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    obtain ⟨k,hk⟩ := ih.1
    obtain ⟨j,hj⟩ := ih.2
    refine ⟨(tr z)*j-z.norm*k+(m+2:ℤ)*(tr z)^m,?_⟩
    have hrec :=  trace_recurrence z (m+2)
    change tr (z^(m+4))=_ at hrec ⊢
    change tr (z^(m+3))=_ at hj
    rw [hrec,hj,hk]
    push_cast
    simp only [pow_succ]; ring

theorem trace_mod_norm (z : E) {h : ℕ} (hh : 0<h) : z.norm ∣ tr (z^h)-(tr z)^h := by
  rcases h with _|(_|n)
  · omega
  · simp
  obtain ⟨k,eq⟩ := trace_second_order z n
  refine ⟨-(n+2:ℤ)*(tr z)^n+k*z.norm,?_⟩
  linear_combination eq

theorem eis_root_of_coprime_six {n : ℕ} (cop6 : n.Coprime 6)
    {A B v : E} (ab : IsRelPrime A B) (eq : A*B=v^n) : ∃ z : E, z^n=A := by
  letI := UniqueFactorizationMonoid.toGCDMonoid E
  obtain ⟨z,e,he⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr ab) eq
  have ep := Nat.ModEq.pow_totient cop6
  rw [show (6:ℕ).totient=2 by decide,sq] at ep
  have adjust : (e:E)^(n*n)=(e:E) := by
    simpa using pow_eq_pow_of_modEq ep (eis_unit_six e)
  exact ⟨z*(e:E)^n,by rw [mul_pow,←pow_mul,adjust,he]⟩

theorem unramified_power_trace {n a d u v : ℕ} (cop6 : n.Coprime 6)
    (hn : Odd n) (df : d.Coprime (quad a d)) (hd : d=u^n) (hf : quad a d=v^n) :
    ∃ z : E, z.norm=(v:ℤ) ∧ tr (z^n)=(u:ℤ)^n := by
  obtain ⟨st,norm,trace⟩ := eins a d
  let A := eisen a d
  have eq : A*star A=(v:E)^n := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp only [A]; rw [norm,hf]; push_cast; rfl
  have hcop : IsRelPrime A (star A) := by
    intro g g1 g2
    have den : g∣(d:E) := st ▸ dvd_add g1 g2
    have num : g∣(quad a d:E) := by
      rw [hf]; push_cast; exact eq ▸ dvd_mul_of_dvd_left g1 (star A)
    exact (df.cast (R:=E)).isUnit_of_dvd' den num
  obtain ⟨z,he⟩ := eis_root_of_coprime_six cop6 hcop eq
  have zn : z.norm=(v:ℤ) := by
    have h := congrArg QuadraticAlgebra.norm he
    dsimp only [A] at h
    rw [norm,hf,map_pow,Nat.cast_pow] at h
    exact hn.pow_injective h
  exact ⟨z,zn,he ▸ trace.trans (by rw [hd,Nat.cast_pow])⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The normalized ramified Eisenstein power underlying a positive sum of cubes. -/
structure RamifiedPowerLayer (x y b n : ℕ) where
  u : ℕ
  v : ℕ
  z : E
  u_pos : 0<u
  v_pos : 0<v
  three_u : 3∣u
  cop : u.Coprime v
  base : b=u*v
  linear : 3*(x+y)=u^n
  quadratic : (x:ℤ)^2-x*y+(y:ℤ)^2=3*(v:ℤ)^n
  small : v≤u^2
  norm : z.norm=(v:ℤ)
  imaginary : (u:ℤ)^n= -9*(z^n).im

theorem ramified_power_layer {x y b n : ℕ} (xp : 0<x) (yp : 0<y) (bp : 0<b)
    (xy : x.Coprime y) (eq : x^3+y^3=b^n) (ram : 3∣x+y) (nc : n.Coprime 6) (odd : Odd n) :
    Nonempty (RamifiedPowerLayer x y b n) := by
  obtain ⟨j,hj⟩ := ram
  let γ : E := ⟨(x:ℤ)-2*j,-(j:ℤ)⟩
  let F := γ.norm.natAbs
  have fi : (F:ℤ)=γ.norm := Int.natAbs_of_nonneg (eis_norm_nonneg _)
  have form : (F:ℤ)=(x:ℤ)^2-3*x*j+3*(j:ℤ)^2 := by rw [fi,eis_norm]; dsimp [γ]; ring
  have lin : (x:ℤ)+y=3*j := by exact_mod_cast hj
  have quad : (x:ℤ)^2-x*y+(y:ℤ)^2=3*F := by
    rw [form]
    linear_combination ((y:ℤ)-2*x+3*j)*lin
  have df : (9*j).Coprime F := by
    by_contra hh
    obtain ⟨q,qp,qd,qf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have qj : q∣3*j := by
      rw [show 9*j=3*(3*j) by ring] at qd
      rcases qp.dvd_mul.mp qd with d|d
      · exact dvd_mul_of_dvd_left d _
      · exact d
    have qji : (q:ℤ)∣3*(j:ℤ) := by exact_mod_cast qj
    have qfi : (q:ℤ)∣(F:ℤ) := by exact_mod_cast qf
    let : Fact q.Prime := ⟨qp⟩
    have jq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qji
    have fq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qfi
    have frm := congrArg (fun a:ℤ => (a:ZMod q)) form
    push_cast at jq fq frm
    have xzero : (x:ZMod q)^2=0 := by linear_combination fq-frm+((x:ZMod q)-(j:ZMod q))*jq
    have qx := (ZMod.natCast_eq_zero_iff _ _).mp (show (x:ZMod q)=0 by simpa using xzero)
    have qy := (Nat.dvd_add_right qx).mp (show q∣x+y from hj ▸ qj)
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt qx qy) xy
  have prod : (9*j)*F=b^n := by
    have eqi : (x:ℤ)^3+(y:ℤ)^3=(b:ℤ)^n := by exact_mod_cast eq
    exact_mod_cast (show (9*(j:ℤ))*F=(b:ℤ)^n by
      linear_combination eqi-(x+y)*quad-3*(F:ℤ)*lin)
  have nn : n≠0 := by obtain ⟨e,h⟩ := odd; omega
  obtain ⟨u,du⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.gcd_eq_one) prod
  obtain ⟨v,dv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.symm.gcd_eq_one)
    ((mul_comm ..).trans prod)
  have bv : b=u*v := (Nat.pow_left_inj nn).mp (by rw [mul_pow,←du,←dv,prod])
  have uv : u.Coprime v := by
    by_contra hh
    obtain ⟨q,qp,qu,qv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt (du ▸ dvd_pow qu nn) (dv ▸ dvd_pow qv nn)) df
  have zn : γ.norm=(v:ℤ)^n := fi.symm.trans (by exact_mod_cast dv)
  have fac : γ*star γ=(v:E)^n := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,zn,map_pow,map_natCast]
  have diff : (γ-star γ)^2= -(3*(j:ℕ)^2:E) := by
    ext <;> simp [γ,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.star_mk,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
      show (3:E).re=3 by decide,show (3:E).im=0 by decide] <;> ring
  have cp : (3*j^2).Coprime F := (df.pow_left 2).of_dvd_left ⟨27,by ring⟩
  have cop : IsRelPrime γ (star γ) := by
    intro g g1 g2
    have A : g∣(v:E)^n := fac ▸ dvd_mul_of_dvd_left g1 _
    have D := dvd_pow (dvd_sub g1 g2) (by decide : (2:ℕ)≠0)
    rw [diff,dvd_neg] at D
    have h : IsCoprime (3*(j:E)^2) ((v:E)^n) := by
      rw [dv] at cp
      exact_mod_cast cp.cast (R:=E)
    exact h.isRelPrime D A
  obtain ⟨z,hz⟩ := eis_root_of_coprime_six nc cop fac
  have nor : z.norm=(v:ℤ) := by rw [←hz,map_pow] at zn; exact odd.pow_injective zn
  have ui : 3*(x+y)=u^n := by rw [hj,←du]; ring
  have vi : (x:ℤ)^2-x*y+(y:ℤ)^2=3*(v:ℤ)^n := quad.trans (by rw [dv,Nat.cast_pow])
  have small : v≤u^2 := by
    by_contra! neg
    have strict := Nat.pow_lt_pow_left neg nn
    rw [pow_right_comm,←ui] at strict
    have lt : (3*((x:ℤ)+y))^2 < (v:ℤ)^n := by exact_mod_cast strict
    nlinarith [sq_nonneg ((x:ℤ)+y),mul_nonneg (show 0≤(x:ℤ) by positivity) (show 0≤(y:ℤ) by positivity)]
  refine ⟨⟨u,v,z,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
    Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
    Nat.prime_three.dvd_of_dvd_pow (show 3∣u^n by rw [←ui]; exact dvd_mul_right _ _),
    uv,bv,ui,vi,small,nor,?_⟩⟩
  rw [hz]
  change (u:ℤ)^n= -9 * -(j:ℤ)
  have eqi : 9*(j:ℤ)=(u:ℤ)^n := by exact_mod_cast du
  linarith

end BealLayers.QuinticCubes

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- For any multiple 3^t M of 3, the Eisenstein root has unit norm at 3
and its nth power has imaginary coefficient exactly -3^(t-1) M. -/
theorem cubic_ramified_eisenstein_extract_general {U V C r n t M : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (tg : 1≤t) (lf : U+V=3^t*M)
    (rp : 0<r) (eq : U^3+V^3=C^r) (np : n.Prime) (ng : 5≤n) (nr : n∣r) :
    ∃ (z : E) (v : ℕ), 0<v ∧ ¬3∣v ∧ z.norm=(v:ℤ) ∧
      (z^n).im = -((3:ℤ)^(t-1)*(M:ℤ)) ∧
      (U:ℤ)^2-(U:ℤ)*V+(V:ℤ)^2 = 3*(v:ℤ)^n := by
  have cp : 0<C := by
    by_contra! h
    have zz : C=0 := by omega
    rw [zz,zero_pow rp.ne'] at eq
    have hp := Nat.pow_pos up (n:=3)
    omega
  have eqn : U^3+V^3=(C^(r/n))^n := by
    rwa [← pow_mul, Nat.div_mul_cancel nr]
  have nc : n.Coprime 6 := np.coprime_iff_not_dvd.mpr (by
    intro div
    rw [show 6=2*3 by decide] at div
    rcases np.dvd_mul.mp div with h | h
    · have := Nat.le_of_dvd (by decide : 0<2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0<3) h
      omega)
  have no := np.odd_of_ne_two (by omega)
  have dl : 3∣U+V := lf ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) M
  obtain ⟨s⟩ := ramified_power_layer up vp (pow_pos cp _) co eqn dl nc no
  have nv : ¬3∣s.v := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) s.three_u h) s.cop
  have hL : 3*(U+V)=9*3^(t-1)*M := by
    rw [lf]
    have e : (3:ℕ)^t=3*3^(t-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1≤t)]
    rw [e]
    ring
  have power : s.u^n=9*3^(t-1)*M := s.linear.symm.trans hL
  have powerZ : (s.u:ℤ)^n=9*(3:ℤ)^(t-1)*M := by exact_mod_cast power
  have im := s.imaginary
  exact ⟨s.z,s.v,s.v_pos,nv,s.norm,by linarith only [im,powerZ],s.quadratic⟩

/-- On the pure 3-power line the distinguished coefficient has absolute
value exactly 3^(t-1). -/
theorem cubic_three_power_eisenstein_extract {U V C r n t : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (tg : 2≤t) (lf : U+V=3^t)
    (rp : 0<r) (eq : U^3+V^3=C^r) (np : n.Prime) (ng : 5≤n) (nr : n∣r) :
    ∃ (z : E) (v : ℕ), 0<v ∧ ¬3∣v ∧ z.norm=(v:ℤ) ∧
      (z^n).im = -((3^(t-1) : ℕ):ℤ) ∧
      (U:ℤ)^2-(U:ℤ)*V+(V:ℤ)^2 = 3*(v:ℤ)^n := by
  simpa using cubic_ramified_eisenstein_extract_general (M:=1) up vp co (by omega : 1≤t)
    (by simpa using lf) rp eq np ng nr

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem im_vanishes_on_powers (z : E) (hz : z.im=0) (n : ℕ) :
    (z^n).im=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ,QuadraticAlgebra.im_mul,hz,ih]

/-- The 3-part of the linear factor forces a lower bound for the norm
of the same Eisenstein root that gives the real upper bound. -/
theorem cubic_ramified_norm_window {U V C r p t M : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (tg : 1≤t) (lf : U+V=3^t*M) (rp : 0<r)
    (eq : U^3+V^3=C^r) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    ∃ v : ℕ, 3*(3^(t-1))^2 ≤ 4*v ∧ 3*v^p < (U+V)^2 := by
  obtain ⟨z,v,_vp,nv,norm,im,quad⟩ :=
    cubic_ramified_eisenstein_extract_general up vp co tg lf rp eq pp pg pr
  let J : ℕ := 3^(t-1)
  have jp : 0<J := pow_pos (by decide : 0<3) _
  have mp : 0<M := by by_contra! h; simp [Nat.le_zero.mp h] at lf; omega
  have ndi : ¬3∣p := fun h => (show p≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
  have nzn : ¬(3:ℤ)∣z.norm := by rw [norm]; exact_mod_cast nv
  have rim : (J:ℤ) ∣ (z^p).im := by
    rw [im]; exact ⟨-(M:ℤ), by simp [J]⟩
  have dz : (J:ℤ) ∣ z.im := by
    exact_mod_cast (eis_three_pow_dvd_im_pow_iff z ndi nzn (t-1)).mp (by exact_mod_cast rim)
  have nz : z.im≠0 := by
    intro zero
    have bad := im_vanishes_on_powers z zero p
    rw [im] at bad
    exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by decide : (3:ℤ)≠0))
      (by exact_mod_cast mp.ne'))) bad
  obtain ⟨k,hk⟩ := dz
  have kn : k≠0 := fun e => nz (by simp [hk,e])
  have k2 : (1:ℤ)≤k^2 := by have := sq_pos_of_ne_zero kn; omega
  have lim : (J:ℤ)^2≤z.im^2 := by
    rw [hk,mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg (J:ℤ)) (sub_nonneg.mpr k2)]
  rw [eis_norm] at norm
  refine ⟨v,?_,?_⟩
  · change 3*J^2≤4*v
    exact_mod_cast (show 3*(J:ℤ)^2 ≤ 4*(v:ℤ) by
      nlinarith only [norm,lim,sq_nonneg (2*z.re-z.im)])
  · exact_mod_cast (show 3*(v:ℤ)^p < ((U:ℤ)+V)^2 by
      nlinarith only [quad,mul_pos (show (0:ℤ)<U by exact_mod_cast up)
        (show (0:ℤ)<V by exact_mod_cast vp)])

/-- For any cofactor M, the size of the 3-primary layer is limited by M
and every prime p at least five dividing the output exponent. -/
theorem cubic_ramified_cofactor_growth {U V C r p t M : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (tg : 1≤t) (lf : U+V=3^t*M) (rp : 0<r)
    (eq : U^3+V^3=C^r) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    (3*(3^(t-1))^2)^(p-1) < 4^p*M^2 := by
  obtain ⟨v,lo,hi⟩ := cubic_ramified_norm_window up vp co tg lf rp eq pp pg pr
  let K : ℕ := 3*(3^(t-1))^2
  have sub : t-1+1=t := Nat.sub_add_cancel tg
  have line : (U+V)^2 = 3*K*M^2 := by
    rw [lf,show 3^t=3^(t-1)*3 by rw [←pow_succ,sub]]
    dsimp [K]
    ring
  have powlo := Nat.pow_le_pow_left lo p
  change K^p≤(4*v)^p at powlo
  rw [mul_pow 4 v] at powlo
  have all : 3*K*(K^(p-1)) < 3*K*(4^p*M^2) := calc
    _ = 3*K^p := by rw [mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤p)]
    _ ≤ 3*(4^p*v^p) := Nat.mul_le_mul_left _ powlo
    _ = 4^p*(3*v^p) := by ring
    _ < 4^p*(U+V)^2 := Nat.mul_lt_mul_of_pos_left hi (by positivity)
    _ = _ := by rw [line]; ring
  exact Nat.lt_of_mul_lt_mul_left all

/-- On the positive primitive cubic layer with linear sum 3^t and t≥2,
every output exponent at least two is excluded. -/
theorem cubic_three_power_line_no_high_power {U V t C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (tg : 2≤t) (lf : U+V=3^t) (rg : 2≤r) :
    U^3+V^3≠C^r := by
  intro eq
  have rp : 0<r := by omega
  have cp : 0<C := by
    by_contra! c
    simp [Nat.le_zero.mp c,zero_pow rp.ne'] at eq
    omega
  let p := r.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : r≠1)
  obtain ⟨k,hk⟩ := Nat.minFac_dvd r
  change r=p*k at hk
  by_cases two : p=2
  · apply cubic_three_power_line_not_square (W:=C^k) up vp co tg lf
    rw [eq,hk,two,Nat.mul_comm 2 k,pow_mul]
  by_cases three : p=3
  · apply fermatLastTheoremThree U V (C^k) up.ne' vp.ne' (pow_ne_zero _ cp.ne')
    rw [eq,hk,three,Nat.mul_comm 3 k,pow_mul]
  have pg : 5≤p := by have := pp.two_le; have := Nat.odd_iff.mp (pp.odd_of_ne_two two); omega
  have bad := cubic_ramified_cofactor_growth (M:=1) up vp co (by omega : 1≤t)
    (by simpa using lf) rp eq pp pg ⟨k,hk⟩
  simp only [one_pow,mul_one] at bad
  have j : 3≤3^(t-1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤t-1 by omega)
  have cap : 4^2≤3*(3^(t-1))^2 := by nlinarith
  have bound : 4^p≤(3*(3^(t-1))^2)^(p-1) := calc
    _ ≤ 4^(2*(p-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left cap _
  exact bad.not_ge bound

end BealLayers.LocalGlobal

/-!
The FermatTriangle namespace below is adapted from yachi/lean-playground,
LeanPlayground/PerfectCuboid/FermatTriangle.lean, commit
fa9f1abf44db835b54667120a3c545a7eb2c30e7, licensed under Apache-2.0.
https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/FermatTriangle.lean
Changes: use the pinned Mathlib imports and retain only the descent and the
square-area theorem needed for the power-mark application. The new application
in BealLayers follows the excerpt.
-/

namespace FermatTriangle

/-- A Pythagorean triangle with integer legs `x, y`, hypotenuse `z` and area `s²`: so
`x² + y² = z²` and `x y / 2 = s²`. Fermat's theorem says there is none. -/
def IsSqAreaTriangle (x y z s : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < s ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y = 2 * s ^ 2

namespace IsSqAreaTriangle

variable {x y z s : ℤ}

theorem swap (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle y x z s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hy, hx, hs, by linear_combination h1, by linear_combination h2⟩

theorem abs_hyp (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle x y |z| s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hx, hy, hs, by rw [sq_abs]; exact h1, h2⟩

theorem hyp_pos (h : IsSqAreaTriangle x y z s) (hz : 0 ≤ z) : 0 < z := by
  obtain ⟨hx, hy, -, h1, -⟩ := h
  rcases hz.lt_or_eq with hz | rfl
  · exact hz
  · nlinarith

end IsSqAreaTriangle

/-! ### Coprime factors of a square are squares -/

/-- If `a b = c²` with `a, b` coprime and `a > 0`, then `a` is the square of a positive integer. -/
theorem exists_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) : ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime h heq
  · refine ⟨|r|, abs_pos.mpr ?_, by rw [sq_abs, hr]⟩
    rintro rfl
    simp at hr
    omega
  · nlinarith [sq_nonneg r]

/-- If `a b = c²` with `a, b` coprime and positive, then both are squares. -/
theorem exists_sq_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) (hb : 0 < b) : ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ a = r ^ 2 ∧ b = t ^ 2 := by
  obtain ⟨r, hr, hr'⟩ := exists_sq_eq_of_isCoprime h heq ha
  obtain ⟨t, ht, ht'⟩ := exists_sq_eq_of_isCoprime h.symm (by rw [mul_comm]; exact heq) hb
  exact ⟨r, t, hr, ht, hr', ht'⟩

/-! ### Coprimality of `m, n, m - n, m + n` -/

theorem isCoprime_left_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, -v, by linear_combination huv⟩

theorem isCoprime_left_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u - v, v, by linear_combination huv⟩

theorem isCoprime_right_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v + u, u, by linear_combination huv⟩

theorem isCoprime_right_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v - u, u, by linear_combination huv⟩

/-- For coprime `m, n` of opposite parity, `m - n` and `m + n` are coprime. -/
theorem isCoprime_sub_add_of_odd {m n : ℤ} (h : IsCoprime m n) (hodd : Odd (m - n)) :
    IsCoprime (m - n) (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hodd
  exact ⟨1 - k * (u - v), -(k * (u + v)), by linear_combination (-2 * k) * huv + hk⟩

/-- Coprime `u + v` and `u - v` force coprime `u` and `v`. -/
theorem isCoprime_of_isCoprime_add_sub {u v : ℤ} (h : IsCoprime (u + v) (u - v)) :
    IsCoprime u v := by
  obtain ⟨α, β, hαβ⟩ := h
  exact ⟨α + β, α - β, by linear_combination hαβ⟩

/-! ### The descent step -/

/-- One step of Fermat's descent, for a primitive triangle whose odd leg is `x`. -/
theorem descent_of_odd {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z)
    (hc : IsCoprime x y) (hx : x % 2 = 1) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  obtain ⟨hx0, hy0, hs0, h1, h2⟩ := h
  have hpt : PythagoreanTriple x y z := by unfold PythagoreanTriple; linear_combination h1
  obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hx hz
  have hm : 0 < m := by
    rcases hm0.lt_or_eq with hm | rfl
    · exact hm
    · simp at hy0
  have hn : 0 < n := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  have hnm : n < m := by
    by_contra hnm
    rw [not_lt] at hnm
    nlinarith
  have hcop : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hodd : Odd (m - n) := by
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hprod : m * (n * ((m - n) * (m + n))) = s ^ 2 := by
    have : 2 * (m * (n * ((m - n) * (m + n)))) = 2 * s ^ 2 := by linear_combination h2
    exact mul_left_cancel₀ two_ne_zero this
  have hsub : 0 < m - n := by omega
  have hadd : 0 < m + n := by omega
  -- the four pairwise coprime factors are squares
  have hc1 : IsCoprime m (n * ((m - n) * (m + n))) :=
    hcop.mul_right ((isCoprime_left_sub hcop).mul_right (isCoprime_left_add hcop))
  obtain ⟨a, e, ha, -, ham, hen⟩ := exists_sq_sq_eq_of_isCoprime hc1 hprod hm (by positivity)
  have hc2 : IsCoprime n ((m - n) * (m + n)) :=
    (isCoprime_right_sub hcop).mul_right (isCoprime_right_add hcop)
  obtain ⟨b, f, hb, -, hbn, hf⟩ := exists_sq_sq_eq_of_isCoprime hc2 hen hn (by positivity)
  have hc3 : IsCoprime (m - n) (m + n) := isCoprime_sub_add_of_odd hcop hodd
  obtain ⟨d, c, hd, hc, hdmn, hcmn⟩ := exists_sq_sq_eq_of_isCoprime hc3 hf hsub hadd
  -- `c` and `d` have the same parity, so `u = (c + d)/2` and `v = (c - d)/2` are integers
  have hcd : Even (c + d) := by
    have h2m : Even (c ^ 2 + d ^ 2) := ⟨m, by linear_combination -hcmn - hdmn⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2m
    exact Int.even_add.mpr h2m
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, c = u + v := ⟨c - u, by ring⟩
  obtain rfl : d = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  -- the new triangle
  have hsq : u ^ 2 + v ^ 2 = a ^ 2 := by
    have : 2 * (u ^ 2 + v ^ 2) = 2 * a ^ 2 := by linear_combination -hcmn - hdmn + 2 * ham
    exact mul_left_cancel₀ two_ne_zero this
  have h2uv : 2 * (u * v) = b ^ 2 := by
    have : 2 * (2 * (u * v)) = 2 * b ^ 2 := by linear_combination hdmn - hcmn + 2 * hbn
    exact mul_left_cancel₀ two_ne_zero this
  have hbe : Even b := by
    rw [← Int.even_pow' two_ne_zero, ← h2uv]
    exact even_two_mul _
  obtain ⟨b', rfl⟩ := hbe
  have hb' : 0 < b' := by omega
  have huv : u * v = 2 * b' ^ 2 := by
    have : 2 * (u * v) = 2 * (2 * b' ^ 2) := by linear_combination h2uv
    exact mul_left_cancel₀ two_ne_zero this
  have hcop' : IsCoprime u v := by
    apply isCoprime_of_isCoprime_add_sub
    have := hc3.symm
    rw [hcmn, hdmn] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)
  have hlt : a < m ^ 2 + n ^ 2 := by
    have h1 : a ≤ a ^ 2 := by rw [sq]; exact le_mul_of_one_le_left ha.le (by omega)
    have h2 : m ≤ m ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hm.le (by omega)
    have h3 : 1 ≤ n ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    linarith
  exact ⟨u, v, a, b', ⟨hu0, hv, hb', hsq, huv⟩, ha, hcop', hlt⟩

/-- One step of Fermat's descent: a primitive triangle with square area and hypotenuse `z`
gives one with hypotenuse `z' < z`. -/
theorem descent {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z) (hc : IsCoprime x y) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · rcases Int.emod_two_eq_zero_or_one y with hy | hy
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy)
      rw [Int.isUnit_iff] at this
      omega
    · exact descent_of_odd h.swap hz hc.symm hy
  · exact descent_of_odd h hz hc hx

/-- No primitive triangle with square area: the descent cannot go on forever. -/
theorem not_isSqAreaTriangle_of_isCoprime :
    ∀ (k : ℕ) {x y z s : ℤ}, 0 < z → z ≤ k → IsSqAreaTriangle x y z s → IsCoprime x y → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z s hz hzk h hc
    obtain ⟨x', y', z', s', h', hz', hc', hlt⟩ := descent h hz hc
    refine ih z'.toNat ?_ hz' (Int.self_le_toNat z') h' hc'
    omega

/-! ### Removing a common factor -/

/-- Dividing a triangle with square area by `gcd (x, y)` gives a primitive one. -/
theorem IsSqAreaTriangle.exists_isCoprime {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ IsCoprime x' y' := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := by
    by_contra hx'
    rw [not_lt] at hx'
    nlinarith
  have hy' : 0 < y' := by
    by_contra hy'
    rw [not_lt] at hy'
    nlinarith
  -- `g ∣ z`
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -h1⟩
  have h1' : x' ^ 2 + y' ^ 2 = z' ^ 2 := by
    have : (g : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2) = (g : ℤ) ^ 2 * z' ^ 2 := by linear_combination h1
    exact mul_left_cancel₀ hg2 this
  -- `g ∣ s`, in two steps: `g ∣ 2 s`, and the quotient is even
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ 2 * s := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨2 * (x' * y'), by linear_combination -2 * h2⟩
  have ht2 : t ^ 2 = 2 * (x' * y') := by
    have : (g : ℤ) ^ 2 * t ^ 2 = (g : ℤ) ^ 2 * (2 * (x' * y')) := by
      linear_combination -(2 * s + g * t) * ht - 2 * h2
    exact mul_left_cancel₀ hg2 this
  have hte : Even t := by
    rw [← Int.even_pow' two_ne_zero, ht2]
    exact even_two_mul _
  obtain ⟨t', rfl⟩ := hte
  have hs' : s = g * t' := by
    have : 2 * s = 2 * (g * t') := by linear_combination ht
    exact mul_left_cancel₀ two_ne_zero this
  have hxy : x' * y' = 2 * t' ^ 2 := by
    have : 2 * (x' * y') = 2 * (2 * t' ^ 2) := by linear_combination -ht2
    exact mul_left_cancel₀ two_ne_zero this
  have ht' : 0 < t' := by
    by_contra ht'
    rw [not_lt] at ht'
    nlinarith
  exact ⟨x', y', z', t', ⟨hx', hy', ht', h1', hxy⟩, Int.isCoprime_iff_gcd_eq_one.mpr hcop⟩

/-! ### Fermat's theorem -/

/-- **Fermat's right triangle theorem.** No Pythagorean triangle with integer sides has an area
that is a perfect square. -/
theorem not_isSqAreaTriangle (x y z s : ℤ) : ¬ IsSqAreaTriangle x y z s := by
  intro h
  obtain ⟨x', y', z', s', h', hc⟩ := h.exists_isCoprime
  have h'' := h'.abs_hyp
  exact not_isSqAreaTriangle_of_isCoprime |z'|.toNat (h''.hyp_pos (abs_nonneg _))
    (Int.self_le_toNat _) h'' hc

/-- The area `m n (m² − n²)` of the Pythagorean triangle `(m² − n², 2mn, m² + n²)` is never a
square. This is the form used in the fiber-by-fiber attacks on the perfect cuboid problem. -/
theorem not_isSquare_mul_mul_sq_sub_sq {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    ¬ IsSquare (m * n * (m ^ 2 - n ^ 2)) := by
  rintro ⟨s, hs⟩
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
  have hlt : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm two_ne_zero
  apply not_isSqAreaTriangle ((m : ℤ) ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) s
  have hs' : (m : ℤ) * n * (m ^ 2 - n ^ 2) = s * s := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub hle]
    exact_mod_cast hs
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hn.trans hnm
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hsub : (0 : ℤ) < m ^ 2 - n ^ 2 := by
    have : (n : ℤ) ^ 2 < m ^ 2 := by exact_mod_cast hlt
    linarith
  have hs0 : (0 : ℤ) < s := by
    have : (0 : ℤ) < m * n * (m ^ 2 - n ^ 2) := mul_pos (mul_pos hm0 hn0) hsub
    rw [hs'] at this
    nlinarith
  exact ⟨hsub, mul_pos (mul_pos two_pos hm0) hn0, hs0, by ring, by linear_combination 2 * hs'⟩

end FermatTriangle

/- The following excerpt of Genocchi.lean and the definition from CongruentNumber.lean
are adapted from yachi/lean-playground, commit fa9f1abf44db835b54667120a3c545a7eb2c30e7,
under Apache-2.0. Only the part required for the noncongruence of 3 is included.
https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/Genocchi.lean
-/

namespace PerfectCuboid.CongruentRank
def IsCongruent (N : ℚ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * N
end PerfectCuboid.CongruentRank

namespace FermatTriangle

/-! ### Splitting `p w²` among coprime factors -/

/-- If `a b = p w²` with `a, b` coprime and positive and `p > 0` prime, then one of `a, b` is
`p` times a square and the other is a square. -/
theorem sq_split {p a b w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hab : IsCoprime a b) (ha : 0 < a)
    (hb : 0 < b) (h : a * b = p * w ^ 2) :
    (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = p * A ^ 2 ∧ b = B ^ 2) ∨
      (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = A ^ 2 ∧ b = p * B ^ 2) := by
  rcases hp.dvd_or_dvd (⟨w ^ 2, h⟩ : p ∣ a * b) with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · have ha' : 0 < a' := pos_of_mul_pos_right ha hp0.le
    have h' : a' * b = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_left_right) h' ha' hb
    exact Or.inl ⟨A, B, hA, hB, rfl, rfl⟩
  · have hb' : 0 < b' := pos_of_mul_pos_right hb hp0.le
    have h' : a * b' = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_right_right) h' ha hb'
    exact Or.inr ⟨A, B, hA, hB, rfl, rfl⟩

/-- Four pairwise coprime positive factors with product `p w²`: `p` divides exactly one of them,
that one is `p` times a square, and the other three are squares. -/
theorem four_factor {p F₁ F₂ F₃ F₄ w : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h12 : IsCoprime F₁ F₂) (h13 : IsCoprime F₁ F₃) (h14 : IsCoprime F₁ F₄)
    (h23 : IsCoprime F₂ F₃) (h24 : IsCoprime F₂ F₄) (h34 : IsCoprime F₃ F₄)
    (h1 : 0 < F₁) (h2 : 0 < F₂) (h3 : 0 < F₃) (h4 : 0 < F₄)
    (h : F₁ * F₂ * F₃ * F₄ = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((F₁ = p * A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = p * B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = p * C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = p * D ^ 2)) := by
  have hc1 : IsCoprime F₁ (F₂ * (F₃ * F₄)) := h12.mul_right (h13.mul_right h14)
  have hc2 : IsCoprime F₂ (F₃ * F₄) := h23.mul_right h24
  rcases sq_split hp hp0 hc1 h1 (by positivity)
      (by rw [← h]; ring : F₁ * (F₂ * (F₃ * F₄)) = p * w ^ 2) with
    ⟨A, R, hA, -, rfl, hR⟩ | ⟨A, R, hA, -, rfl, hR⟩
  · -- `p ∣ F₁`: the rest is a square
    obtain ⟨B, S, hB, -, rfl, hS⟩ :=
      exists_sq_sq_eq_of_isCoprime hc2 hR h2 (by positivity)
    obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
    exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · rcases sq_split hp hp0 hc2 h2 (by positivity) hR with
      ⟨B, S, hB, -, rfl, hS⟩ | ⟨B, S, hB, -, rfl, hS⟩
    · obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
      exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · rcases sq_split hp hp0 h34 h3 h4 hS with
        ⟨C, D, hC, hD, rfl, rfl⟩ | ⟨C, D, hC, hD, rfl, rfl⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩

/-! ### Non-squares modulo `p` -/

/-- If `c` is not a square mod `p` and `p ∣ x² − c y²`, then `p` divides `x` and `y`. -/
theorem dvd_of_dvd_sq_sub_mul_sq {p : ℕ} [Fact p.Prime] {c x y : ℤ}
    (hc : ¬ IsSquare (c : ZMod p)) (h : (p : ℤ) ∣ x ^ 2 - c * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hy : (p : ℤ) ∣ y := by
    by_contra hy
    have hy0 : (y : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : ((x ^ 2 - c * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h0
    apply hc
    refine ⟨(x : ZMod p) / y, ?_⟩
    field_simp
    linear_combination -h0
  refine ⟨hpr.dvd_of_dvd_pow (n := 2) ?_, hy⟩
  obtain ⟨k, hk⟩ := hy
  obtain ⟨l, hl⟩ := h
  exact ⟨l + c * p * k ^ 2, by rw [hk] at hl; linear_combination hl⟩

/-! ### Triangles and the parameters `r, s` -/

/-- A primitive right triangle `(u, v, A)` is `(r² − s², 2rs, r² + s²)` up to order: so
`u v = 2 r s (r − s)(r + s)` and `A = r² + s²`, with `r > s > 0` coprime of opposite parity. -/
theorem exists_rs {u v A : ℤ} (hu : 0 < u) (hv : 0 < v) (hA : 0 < A) (h : u ^ 2 + v ^ 2 = A ^ 2)
    (hc : IsCoprime u v) :
    ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
  -- the case of an odd first leg
  have key : ∀ {u v : ℤ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = A ^ 2 → IsCoprime u v → u % 2 = 1 →
      ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
        u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
    intro u v hu hv h hc hodd
    have hpt : PythagoreanTriple u v A := by unfold PythagoreanTriple; linear_combination h
    obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
      hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hodd hA
    have hm : 0 < m := by
      rcases hm0.lt_or_eq with hm | rfl
      · exact hm
      · simp at hv
    have hn : 0 < n := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have hnm : n < m := by
      by_contra hnm
      rw [not_lt] at hnm
      nlinarith
    refine ⟨m, n, hn, hnm, Int.isCoprime_iff_gcd_eq_one.mpr hmn, ?_, by ring, rfl⟩
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
  · rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hu2) (Int.dvd_of_emod_eq_zero hv2)
      rw [Int.isUnit_iff] at this
      omega
    · obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ :=
        key hv hu (by linear_combination h) hc.symm hv2
      exact ⟨r, s, h1, h2, h3, h4, by rw [mul_comm]; exact h5, h6⟩
  · exact key hu hv h hc hu2

/-- Fermat's halving step. If `r = A²`, `r − s = C²` and `r + s = D²` are coprime squares, then
`u = (D + C)/2` and `v = (D − C)/2` form a primitive triangle with hypotenuse `A` and
`2 u v = s`. -/
theorem exists_half {r s A C D : ℤ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hr : r = A ^ 2)
    (h3 : r - s = C ^ 2) (h4 : r + s = D ^ 2) (hcop : IsCoprime (r - s) (r + s)) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u ^ 2 + v ^ 2 = A ^ 2 ∧ 2 * (u * v) = s ∧ IsCoprime u v := by
  have hcd : Even (C + D) := by
    have h2 : Even (C ^ 2 + D ^ 2) := ⟨r, by linear_combination -h3 - h4⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2
    exact Int.even_add.mpr h2
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, D = u + v := ⟨D - u, by ring⟩
  obtain rfl : C = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  refine ⟨u, v, hu0, hv, ?_, ?_, ?_⟩
  · have : 2 * (u ^ 2 + v ^ 2) = 2 * A ^ 2 := by linear_combination -h3 - h4 + 2 * hr
    exact mul_left_cancel₀ two_ne_zero this
  · have : 2 * (2 * (u * v)) = 2 * s := by linear_combination h3 - h4
    exact mul_left_cancel₀ two_ne_zero this
  · apply isCoprime_of_isCoprime_add_sub
    have := hcop.symm
    rw [h3, h4] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)

/-- The four factors `r, s, r − s, r + s` are pairwise coprime and positive. -/
theorem four_factor_rs {p r s w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hs : 0 < s) (hsr : s < r)
    (hc : IsCoprime r s) (hodd : Odd (r - s)) (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((r = p * A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = p * B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = p * C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = p * D ^ 2)) :=
  four_factor hp hp0 hc (isCoprime_left_sub hc) (isCoprime_left_add hc) (isCoprime_right_sub hc)
    (isCoprime_right_add hc) (isCoprime_sub_add_of_odd hc hodd) (by omega) hs (by omega)
    (by omega) h

/-! ### The descent for `p ≡ 3 (mod 8)` -/

/-- **Genocchi's descent step for `p ≡ 3 (mod 8)`.** If `r s (r − s)(r + s) = p w²`, then the
same holds for a smaller `r`. Of the four places for `p`, three die modulo `p` and the fourth is
Fermat's halving step. -/
theorem descent_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ} (hs : 0 < s)
    (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn1 : ¬ IsSquare (((-1 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor_rs hP hP0 hs hsr hc hodd h
  rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- `r = p A²`: `C² + D² = 2 p A²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨-, k, hk⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨2 * A ^ 2, by linear_combination -h3 - h4 + 2 * h1⟩ : (p : ℤ) ∣ C ^ 2 - -1 * D ^ 2)
    exact hcop ⟨⟨A ^ 2, h1⟩, ⟨p * k ^ 2 - A ^ 2, by linear_combination h4 - h1 + (D + p * k) * hk⟩⟩
  · -- `s = p B²`: Fermat's halving step
    obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ :=
      exists_half hC hD hs h1 h3 h4 (isCoprime_sub_add_of_odd hc hodd)
    obtain ⟨r', s', hs', hsr', hc', hodd', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
    -- `p B² = 2 u v` is even, so `B` is even
    have hBe : Even B := by
      have : Even ((p : ℤ) * B ^ 2) := ⟨u * v, by linear_combination -h2 - h2uv⟩
      rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
      refine this.resolve_left fun hpe ↦ ?_
      have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
      omega
    obtain ⟨B', rfl⟩ := hBe
    refine ⟨r', s', B', hs', hsr', hc', hodd', ?_, ?_⟩
    · have : 4 * (r' * s' * (r' - s') * (r' + s')) = 4 * (p * B' ^ 2) := by
        linear_combination -2 * hprod + h2uv + h2
      exact mul_left_cancel₀ four_ne_zero this
    · have h1 : A ≤ A ^ 2 := by nlinarith
      nlinarith
  · -- `r − s = p C²`: `D² + p C² = 2 A²`, and `2` is not a square mod `p`
    exfalso
    obtain ⟨hD', hA'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
      (⟨-C ^ 2, by linear_combination -h4 - h3 + 2 * h1⟩ : (p : ℤ) ∣ D ^ 2 - 2 * A ^ 2)
    have hr : (p : ℤ) ∣ r := h1 ▸ dvd_pow hA' two_ne_zero
    have hrs : (p : ℤ) ∣ r + s := h4 ▸ dvd_pow hD' two_ne_zero
    exact hcop ⟨hr, by simpa using dvd_sub hrs hr⟩
  · -- `r + s = p D²`: `A² + B² = p D²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨D ^ 2, by linear_combination -h1 - h2 + h4⟩ : (p : ℤ) ∣ A ^ 2 - -1 * B ^ 2)
    exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, h2 ▸ dvd_pow hB' two_ne_zero⟩

/-! ### The descent for `2p`, `p ≡ 5 (mod 8)` -/

/-- The square of an odd integer is `1` modulo `8`. -/
theorem sq_emod_eight_of_odd {X : ℤ} (h : Odd X) : X ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  have : (2 * k + 1) ^ 2 = 8 * j + 1 := by linear_combination 4 * hj
  omega

/-- A square is `0` or `1` modulo `4`. -/
theorem sq_emod_four (X : ℤ) : X ^ 2 % 4 = 0 ∨ X ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd X with ⟨k, rfl⟩ | h
  · left
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have := sq_emod_eight_of_odd h
    omega

/-- An odd number of the form `X²` or `p X²`, `p ≡ 5 (mod 8)`, is `1` modulo `4`. -/
theorem emod_four_of_odd {p Y X : ℤ} (hp : p % 8 = 5) (hY : Odd Y) (h : Y = X ^ 2 ∨ Y = p * X ^ 2) :
    Y % 4 = 1 := by
  have hX : Odd X := by
    rcases h with rfl | rfl
    · exact (Int.odd_pow' two_ne_zero).mp hY
    · exact (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp hY).2
  have hX2 := sq_emod_eight_of_odd hX
  rcases h with rfl | rfl
  · omega
  · have : p * X ^ 2 % 8 = 5 := by rw [Int.mul_emod, hp, hX2]; rfl
    omega

/-- **Genocchi's descent step for `2p`, `p ≡ 5 (mod 8)`.** If `r s (r − s)(r + s) = 2p w²`,
then the same holds for a smaller `r`. The even one of `r, s` must be `s` (modulo `4`); then of
the four places for `p`, one dies modulo `8`, two die modulo `p` (`2` and `−2` are not squares)
and the last is Fermat's halving step. -/
theorem descent_two_mul_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = 2 * p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = 2 * p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP8 : (p : ℤ) % 8 = 5 := by exact_mod_cast h8
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have hn2' : ¬ IsSquare (((-2 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_ofNat, ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  have hsub := isCoprime_sub_add_of_odd hc hodd
  have hodd' : Odd (r + s) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + s, by linear_combination hk⟩
  rcases Int.even_or_odd s with ⟨s₁, hs₁⟩ | hso
  · -- `s = 2 s₁`
    have hs₁0 : 0 < s₁ := by omega
    have hdvd : s₁ ∣ s := ⟨2, by rw [hs₁]; ring⟩
    have h' : r * s₁ * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r * s₁ * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hs₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_right hdvd) (isCoprime_left_sub hc) (isCoprime_left_add hc)
      ((isCoprime_right_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_right_add hc).of_isCoprime_of_dvd_left hdvd)
      hsub (by omega) hs₁0 (by omega) (by omega) h'
    rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · -- `r = p A²`: modulo `8`, `r ≡ 1` but `p A² ≡ 5`
      exfalso
      have hC8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h3 ▸ hodd))
      have hD8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h4 ▸ hodd'))
      have hro : Odd r := by
        rw [Int.odd_iff]
        obtain ⟨k, hk⟩ := hodd
        omega
      have hA8 : (p : ℤ) * A ^ 2 % 8 = 5 := by
        have hAo : Odd A := (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp (h1 ▸ hro)).2
        rw [Int.mul_emod, hP8, sq_emod_eight_of_odd hAo]; rfl
      have hB4 := sq_emod_four B
      generalize C ^ 2 = c at *
      generalize D ^ 2 = d at *
      generalize B ^ 2 = b at *
      generalize (p : ℤ) * A ^ 2 = a at *
      omega
    · -- `s = 2 p B²`: Fermat's halving step
      obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ := exists_half hC hD hs h1 h3 h4 hsub
      obtain ⟨r', s', hs', hsr', hc', hodd'', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
      have huv' : u * v = p * B ^ 2 := by
        have : 2 * (u * v) = 2 * (p * B ^ 2) := by linear_combination h2uv + hs₁ + 2 * h2
        exact mul_left_cancel₀ two_ne_zero this
      -- `p B² = u v` is even, so `B` is even
      have hBe : Even B := by
        have : Even ((p : ℤ) * B ^ 2) :=
          ⟨r' * s' * (r' - s') * (r' + s'), by linear_combination -huv' + hprod⟩
        rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
        refine this.resolve_left fun hpe ↦ ?_
        have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
        omega
      obtain ⟨B', rfl⟩ := hBe
      refine ⟨r', s', B', hs', hsr', hc', hodd'', ?_, ?_⟩
      · have : 2 * (r' * s' * (r' - s') * (r' + s')) = 2 * (2 * p * B' ^ 2) := by
          linear_combination -hprod + huv'
        exact mul_left_cancel₀ two_ne_zero this
      · have h1 : A ≤ A ^ 2 := by nlinarith
        nlinarith
    · -- `r − s = p C²`: `A² − 2 B² = p C²`, and `2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
        (⟨C ^ 2, by linear_combination -h1 + h3 + hs₁ + 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - 2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
    · -- `r + s = p D²`: `A² + 2 B² = p D²`, and `−2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2'
        (⟨D ^ 2, by linear_combination -h1 + h4 - hs₁ - 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - -2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
  · -- `s` odd, so `r = 2 r₁`; but `r ± s ≡ 1 (mod 4)` forces `r` odd
    exfalso
    obtain ⟨r₁, hr₁⟩ : Even r := by
      rw [Int.even_iff]
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := hso
      omega
    have hdvd : r₁ ∣ r := ⟨2, by rw [hr₁]; ring⟩
    have h' : r₁ * s * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r₁ * s * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hr₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, -, -, -, -, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_add hc).of_isCoprime_of_dvd_left hdvd)
      (isCoprime_right_sub hc) (isCoprime_right_add hc) hsub (by omega) hs (by omega) (by omega) h'
    have key : (r - s = C ^ 2 ∨ r - s = p * C ^ 2) → (r + s = D ^ 2 ∨ r + s = p * D ^ 2) →
        False := fun h3 h4 ↦ by
      have := emod_four_of_odd hP8 hodd h3
      have := emod_four_of_odd hP8 hodd' h4
      omega
    rcases H with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    exacts [key (.inl h3) (.inl h4), key (.inl h3) (.inl h4), key (.inr h3) (.inl h4),
      key (.inl h3) (.inr h4)]

/-! ### Infinite descent -/

/-- If every solution of `r s (r − s)(r + s) = m w²` gives one with a smaller `r`, there is none. -/
theorem ne_mul_sq_of_descent {m : ℤ}
    (step : ∀ {r s w : ℤ}, 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) = m * w ^ 2 →
      ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
        r' * s' * (r' - s') * (r' + s') = m * w' ^ 2 ∧ r' < r)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ m * w ^ 2 := by
  suffices ∀ k : ℕ, ∀ {r s w : ℤ}, r ≤ k → 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) ≠ m * w ^ 2 from
    this r.toNat (Int.self_le_toNat r) hs hsr hc hodd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r s w hrk hs hsr hc hodd h
    obtain ⟨r', s', w', hs', hsr', hc', hodd', h', hlt⟩ := step hs hsr hc hodd h
    exact ih r'.toNat (by omega) (Int.self_le_toNat r') hs' hsr' hc' hodd' h'

/-! ### From rational triangles to `r, s` -/

/-- If `R g² = m D²` with `m` squarefree and `g ≠ 0`, then `R = m w²`. -/
theorem eq_mul_sq_of_squarefree {m R g D : ℤ} (hm : Squarefree m) (hg : g ≠ 0)
    (h : R * g ^ 2 = m * D ^ 2) : ∃ w : ℤ, R = m * w ^ 2 := by
  obtain ⟨k, g₁, D₁, hk, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left D hg)
  have hk2 : ((k : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk.ne')
  have h' : R * g₁ ^ 2 = m * D₁ ^ 2 :=
    mul_right_cancel₀ hk2 (by linear_combination h)
  have hdvd : g₁ ^ 2 ∣ m * D₁ ^ 2 := ⟨R, by linear_combination -h'⟩
  have hg₁ : g₁ * g₁ ∣ m := by
    rw [← sq]
    exact ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow).dvd_of_dvd_mul_right hdvd
  rcases Int.isUnit_iff.mp (hm g₁ hg₁) with rfl | rfl <;>
    exact ⟨D₁, by linear_combination h'⟩

/-- A rational right triangle of squarefree area `m` gives coprime `r > s > 0` of opposite parity
with `r s (r − s)(r + s) = m w²`. -/
theorem exists_rs_of_isCongruent {m : ℕ} (hm : Squarefree m)
    (h : PerfectCuboid.CongruentRank.IsCongruent (m : ℚ)) :
    ∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = m * w ^ 2 := by
  obtain ⟨x, y, z, hx, hy, h1, h2⟩ := h
  -- clear denominators
  set D : ℤ := x.den * y.den * z.den with hD
  have hDq : (D : ℚ) = x.den * y.den * z.den := by simp [hD]
  have hD0 : (0 : ℚ) < D := by rw [hDq]; positivity
  have hX : (x.num : ℚ) * y.den * z.den = x * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hY : (y.num : ℚ) * x.den * z.den = y * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hZ : (z.num : ℚ) * x.den * y.den = z * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  set X : ℤ := x.num * y.den * z.den
  set Y : ℤ := y.num * x.den * z.den
  set Z : ℤ := z.num * x.den * y.den
  have hX0 : 0 < X := by
    have : (0 : ℚ) < X := by push_cast [X]; rw [hX]; positivity
    exact_mod_cast this
  have hY0 : 0 < Y := by
    have : (0 : ℚ) < Y := by push_cast [Y]; rw [hY]; positivity
    exact_mod_cast this
  have hXYZ : X ^ 2 + Y ^ 2 = Z ^ 2 := by
    have : (X : ℚ) ^ 2 + (Y : ℚ) ^ 2 = (Z : ℚ) ^ 2 := by
      push_cast [X, Y, Z]; rw [hX, hY, hZ]; linear_combination (D : ℚ) ^ 2 * h1
    exact_mod_cast this
  have hXY : X * Y = 2 * m * D ^ 2 := by
    have : (X : ℚ) * Y = 2 * m * (D : ℚ) ^ 2 := by
      push_cast [X, Y]; rw [hX, hY]; linear_combination (D : ℚ) ^ 2 * h2
    exact_mod_cast this
  clear_value X Y Z D
  -- divide by `g = gcd (X, Y)`
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left Y hX0.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := pos_of_mul_pos_left hX0 hg.le
  have hy' : 0 < y' := pos_of_mul_pos_left hY0 hg.le
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ Z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -hXYZ⟩
  have h1' : x' ^ 2 + y' ^ 2 = |z'| ^ 2 := by
    rw [sq_abs]
    exact mul_right_cancel₀ hg2 (by linear_combination hXYZ)
  have hz' : 0 < |z'| := by
    rcases (abs_nonneg z').lt_or_eq with h | h
    · exact h
    · rw [← h] at h1'; nlinarith
  obtain ⟨r, s, hs, hsr, hc, hodd, hprod, -⟩ :=
    exists_rs hx' hy' hz' h1' (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  obtain ⟨w, hw⟩ := eq_mul_sq_of_squarefree (Int.squarefree_natCast.mpr hm) hg.ne'
    (R := r * s * (r - s) * (r + s)) (D := D)
    (mul_left_cancel₀ two_ne_zero (by linear_combination -(g : ℤ) ^ 2 * hprod + hXY))
  exact ⟨r, s, w, hs, hsr, hc, hodd, hw⟩

/-! ### Genocchi's theorems -/

/-- `r s (r − s)(r + s) ≠ p w²` for a prime `p ≡ 3 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_prime_mul_sq_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_three_mod_eight hp h8) hs hsr hc hodd

/-- `r s (r − s)(r + s) ≠ 2p w²` for a prime `p ≡ 5 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_two_mul_prime_mul_sq_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ 2 * p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_two_mul_five_mod_eight hp h8) hs hsr hc hodd

/-- **Genocchi (1855).** A prime `p ≡ 3 (mod 8)` is not a congruent number. -/
theorem not_isCongruent_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    ¬ PerfectCuboid.CongruentRank.IsCongruent (p : ℚ) := fun h ↦ by
  obtain ⟨r, s, w, hs, hsr, hc, hodd, h⟩ := exists_rs_of_isCongruent hp.prime.squarefree h
  exact ne_prime_mul_sq_three_mod_eight hp h8 hs hsr hc hodd h


end FermatTriangle

namespace BealLayers

/-- Genocchi's noncongruence of 3 excludes a fourth-power gap whenever
its squarefree part is exactly 3. All three roots are positive. -/
theorem no_three_square_between_quartics {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x^4 ≠ y^4+3*z^2 := by
  intro h
  have eqn : (x:ℚ)^4=(y:ℚ)^4+3*(z:ℚ)^2 := by exact_mod_cast h
  have gap : 0 < (x:ℚ)^4-(y:ℚ)^4 := by nlinarith [sq_pos_of_pos (by positivity : 0 < (z:ℚ))]
  let D : ℚ := (x:ℚ)*y*z
  have hd : 0 < D := by dsimp [D]; positivity
  apply FermatTriangle.not_isCongruent_prime_three_mod_eight (p:=3) (by decide) (by decide)
  refine ⟨((x:ℚ)^4-y^4)/D, (2*(x:ℚ)^2*y^2)/D, ((x:ℚ)^4+y^4)/D,
    div_pos gap hd, div_pos (by positivity) hd, ?_, ?_⟩
  · field_simp
    ring
  · change ((x:ℚ)^4-y^4)/D * (2*(x:ℚ)^2*y^2/D) = 2*3
    rw [show (x:ℚ)^4-y^4=3*(z:ℚ)^2 by linarith]
    dsimp [D]
    field_simp

/-- Eliminate the C1 split in which the factors 4 and 243 remain on
the same side. -/
theorem no_united_972_branch {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : 0 < s) : n^8 ≠ s^4 + 972*m^8 := by
  intro h
  apply no_three_square_between_quartics (x:=n^2) (y:=s) (z:=18*m^4) (by positivity) hs (by positivity)
  linear_combination h

end BealLayers


/-! A quartic descent for the positive mixed signature A³+B⁴=C³.
The fourth-power condition forces two explicit factorizations at the only
possible common prime, 3. -/

namespace BealLayers

private theorem shared_cubic_gap_prime {a s q : ℕ} (hcop : a.Coprime s)
    (hq : q.Prime) (hs : q ∣ s) (hf : q ∣ 3*a^2+3*a*s+s^2) : q = 3 := by
  have rem : q ∣ 3*a*s + s^2 := dvd_add (dvd_mul_of_dvd_right hs _) (dvd_pow hs (by decide))
  have hd := (Nat.dvd_add_left rem).mp (by simpa only [add_assoc] using hf)
  rcases hq.dvd_mul.mp hd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, hq.dvd_of_dvd_pow h, hs⟩) hcop)

private theorem fourth_roots_of_product {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

/-- The two quartic factorizations, with exactly one 3 in the quadratic
factor in the ramified branch. The signs in the difference of cubes make
the statement apply directly to a mixed (3,4,3) Beal signature. -/
theorem cube_gap_quartic_descent {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
      ((¬ 3 ∣ c-a ∧ c-a = u^4 ∧ c^2+c*a+a^2 = v^4 ∧ b=u*v) ∨
       (3 ∣ c-a ∧ c-a = 27*u^4 ∧ c^2+c*a+a^2 = 3*v^4 ∧ b=3*u*v ∧ ¬ 3 ∣ v)) := by
  have hac : a < c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 3
    have pos := Nat.pow_pos hb (n := 4)
    omega
  let s := c-a
  have hs : 0 < s := Nat.sub_pos_of_lt hac
  have cform : c = a+s := by dsimp [s]; omega
  let F := 3*a^2+3*a*s+s^2
  have hf : F = c^2+c*a+a^2 := by rw [cform]; dsimp [F]; ring
  have fac : s*F=b^4 := by
    dsimp [F]
    rw [cform] at eqn
    nlinarith
  have hcop' : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,cform ▸ dvd_add hqa hqs⟩) hcop
  by_cases h3 : 3 ∣ s
  · obtain ⟨k,hk⟩ := h3
    have h3 : 3 ∣ s := ⟨k,hk⟩
    let G := a^2+3*a*k+3*k^2
    have hg : F=3*G := by dsimp [F,G]; rw [hk]; ring
    have h3a : ¬ 3 ∣ a := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h h3) hcop'
    have h3g : ¬ 3 ∣ G := by
      intro h
      have rem : 3 ∣ 3*a*k+3*k^2 := by use a*k+k^2; ring
      have hd := (Nat.dvd_add_left rem).mp (by simpa [G, add_assoc] using h)
      exact h3a ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
    have cg : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply h3g
      have eq : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hd | hd
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd
        · have hqF : q ∣ F := hg ▸ dvd_mul_of_dvd_right hqg 3
          exact shared_cubic_gap_prime hcop' hq hd hqF
      exact eq ▸ hqg
    have fac' : (3*s)*G=b^4 := by rw [← fac,hg]; ring
    obtain ⟨U,v,hs4,hv,hb'⟩ := fourth_roots_of_product cg fac'
    have h3U : 3 ∣ U := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hs4 ▸ dvd_mul_right 3 s)
    obtain ⟨u,hu⟩ := h3U
    have hs' : s=27*u^4 := by rw [hu] at hs4; nlinarith
    have hF' : F = 3*v^4 := hg.trans (congrArg (fun z => 3*z) hv)
    have cop : u.Coprime v := by
      by_contra h
      obtain ⟨q,hq,hqu,hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hqU : q ∣ U := hu ▸ dvd_mul_of_dvd_right hqu 3
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq, hs4 ▸ dvd_pow hqU (by decide),
        hv ▸ dvd_pow hqv (by decide)⟩) cg
    have hb'' : b=3*u*v := by rw [hb',hu]
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inr ⟨h3,hs',hf.symm.trans hF',hb'',
      fun h => h3g (hv ▸ dvd_pow h (by decide))⟩⟩
  · have cg : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared_cubic_gap_prime hcop' hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hb'⟩ := fourth_roots_of_product cg fac
    have cop : u.Coprime v := by
      rw [hu,hv] at cg
      simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 4),
        Nat.coprime_pow_right_iff (by decide : 0 < 4)] using cg
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inl ⟨h3,hu,hf.symm.trans hv,hb'⟩⟩

private theorem no_even_unramified_quartic_cover {k v t : ℕ} (ht : 0 < t)
    (hcop : k.Coprime v) (hvo : Odd v) (hk3 : ¬ 3 ∣ k) :
    v^4 ≠ (8*k^4)^2 + 3*t^2 := by
  intro eqn
  let M := 8*k^4
  have lt : M < v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    dsimp [M] at h
    nlinarith
  let f := v^2-M
  let g := v^2+M
  have sub : f+M=v^2 := Nat.sub_add_cancel lt.le
  have sum : f+g=2*v^2 := by dsimp [g]; omega
  have diff : f+2*M=g := by dsimp [g]; omega
  have prod : f*g=3*t^2 := by
    change f*(v^2+M)=_
    change v^4=M^2+3*t^2 at eqn
    nlinarith [congrArg (fun x : ℕ => x*(v^2+M)) sub]
  have copfg : f.Coprime g := by
    by_contra h
    obtain ⟨q,hq,hf,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have dsum : q ∣ 2*v^2 := sum ▸ dvd_add hf hg
    have ddiff : q ∣ 2*M := (Nat.dvd_add_iff_right hf).mpr (diff ▸ hg)
    by_cases q2 : q ∣ 2
    · have qeq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2
      subst q
      have em : 2 ∣ M := ⟨4*k^4, by dsimp [M]; ring⟩
      exact (hvo.pow (n := 2)).not_two_dvd_nat ((Nat.dvd_add_left em).mp hg)
    · have hqv := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp dsum).resolve_left q2)
      have hqm : q ∣ M := (hq.dvd_mul.mp ddiff).resolve_left q2
      have hq8 : ¬ q ∣ 8 := fun h => q2 (hq.dvd_of_dvd_pow (n := 3) h)
      have hqk := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hqm).resolve_left hq8)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqk,hqv⟩) hcop
  have kunit : (k : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k 3).mp hk3
  have sq_unit : ∀ w : ZMod 3, w ≠ 0 → w^2=1 := by decide
  have km4 : (k : ZMod 3)^4=1 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_unit _ kunit, one_pow]
  have hM : (M : ZMod 3)=2 := by dsimp [M]; push_cast; rw [km4]; decide
  have zz := congrArg (fun n : ℕ => (n : ZMod 3)) eqn
  push_cast at zz
  rw [km4] at zz
  have vv : (v : ZMod 3) ≠ 0 := by
    intro hv
    rw [hv] at zz
    norm_num at zz
    revert zz
    generalize (t : ZMod 3) = z
    decide +revert
  have hfg := congrArg (fun n : ℕ => (n : ZMod 3)) sub
  push_cast at hfg
  rw [hM, sq_unit _ vv] at hfg
  have f2 : (f : ZMod 3) = 2 :=
    (by decide : ∀ z : ZMod 3, z+2=1 → z=2) _ hfg
  have g3 : 3 ∣ g := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (((v^2+M : ℕ) : ZMod 3)) = 0
    push_cast
    rw [hM, sq_unit _ vv]
    decide
  obtain ⟨G,hG⟩ := g3
  have cop' : f.Coprime G := copfg.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have he : f*G=t^2 := by rw [hG] at prod; nlinarith
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop'.gcd_eq_one) he
  rw [hw] at f2
  push_cast at f2
  exact (by decide : ∀ z : ZMod 3, z^2 ≠ 2) _ f2

/-- A positive primitive even unramified quartic cover is impossible. -/
theorem even_unramified_quartic_factor_impossible {k v t : ℕ} (ht : 0<t)
    (cop : k.Coprime v) (vo : Odd v) (k3 : ¬3∣k) :
    v^4 ≠ (8*k^4)^2+3*t^2 :=
  no_even_unramified_quartic_cover ht cop vo k3

/-- If the primitive endpoints have even difference, the ramified branch
is compulsory. This follows by factoring the unramified quartic cover
over the integers and using the impossible square class 2 modulo 3. -/
theorem even_cube_gap_forces_three {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) (heven : 2 ∣ c-a) : 3 ∣ c-a := by
  obtain ⟨u,v,hu,hv,hcopuv,h | h⟩ := cube_gap_quartic_descent hb hcop eqn
  · obtain ⟨hn,hs,hf,_⟩ := h
    have eu := Nat.prime_two.dvd_of_dvd_pow (hs ▸ heven : 2 ∣ u^4)
    obtain ⟨k,hk⟩ := eu
    have he' : 2 ∣ u := ⟨k,hk⟩
    have vo : Odd v := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) he' (even_iff_two_dvd.mp he)) hcopuv
    have k3 : ¬ 3 ∣ k := fun hd => hn (hs ▸ dvd_pow (hk ▸ dvd_mul_of_dvd_right hd 2) (by decide))
    have ac : a < c := by
      by_contra! hh
      have hle := Nat.pow_le_pow_left hh 3
      have pos := Nat.pow_pos hb (n := 4)
      omega
    have cf : c=a+u^4 := by omega
    have pos : 0 < a+8*k^4 := by
      have kk : 0 < k := by omega
      positivity
    apply False.elim
    apply no_even_unramified_quartic_cover pos
      (hcopuv.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo k3
    rw [cf, hk] at hf
    nlinarith
  · exact h.1

/-- Exact descent to two binary quartic covers. The auxiliary integer
c+a must have the displayed square, so a point on a cover retains the
original scale and recovers the candidate equation in the reverse direction. -/
theorem cube_gap_quartic_covers_iff {a b c : ℕ} (hb : 0 < b) (hac : a < c)
    (hcop : a.Coprime c) : a^3+b^4=c^3 ↔
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
    ((Odd u ∧ ¬ 3 ∣ u ∧ c-a=u^4 ∧ 4*v^4=u^8+3*(c+a)^2 ∧ b=u*v) ∨
     (¬ 3 ∣ v ∧ c-a=27*u^4 ∧ 4*v^4=(c+a)^2+243*u^8 ∧ b=3*u*v)) := by
  constructor
  · intro he
    obtain ⟨u,v,hu,hv,cop,branches⟩ := cube_gap_quartic_descent hb hcop he
    refine ⟨u,v,hu,hv,cop,?_⟩
    rcases branches with ⟨h3,hs,hf,hm⟩ | ⟨_,hs,hf,hm,h3⟩
    · have hodd : Odd u := by
        apply Nat.not_even_iff_odd.mp
        intro e
        exact h3 (even_cube_gap_forces_three hb hcop he
          (hs ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)))
      have cf : c=a+u^4 := by omega
      exact Or.inl ⟨hodd,fun h => h3 (hs ▸ dvd_pow h (by decide)),hs,by
        rw [cf] at hf ⊢; nlinarith,hm⟩
    · have cf : c=a+27*u^4 := by omega
      exact Or.inr ⟨h3,hs,by rw [cf] at hf ⊢; nlinarith,hm⟩
  · rintro ⟨u,v,_,_,_,(⟨_,_,hs,hf,hb'⟩ | ⟨_,hs,hf,hb'⟩)⟩
    · have cf : c=a+u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]
    · have cf : c=a+27*u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]

private theorem separate_coprime_octics {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^8) :
    ∃ u v : ℕ, s=u^8 ∧ f=v^8 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (8:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

lemma three_twisted_octics {x y u : ℕ} (hcop : x.Coprime y) (h3 : ¬ 3 ∣ x)
    (he : x*y = 243*u^8) :
    ∃ s t : ℕ, x=s^8 ∧ y=243*t^8 ∧ u=s*t ∧ s.Coprime t := by
  have cop3 : x.Coprime 3 := Nat.Coprime.symm ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)
  have cop' : x.Coprime (27*y) := (cop3.pow_right 3).mul_right hcop
  have adj : x*(27*y)=(3*u)^8 := by nlinarith [congrArg (fun n : ℕ => 27*n) he]
  obtain ⟨s,T,hx,hy,hu⟩ := separate_coprime_octics cop' adj
  have dd : 3 ∣ T := (by decide : Nat.Prime 3).dvd_of_dvd_pow
    (hy ▸ show 3 ∣ 27*y from ⟨9*y,by ring⟩)
  obtain ⟨t, ht⟩ := dd
  rw [ht] at hy hu
  have hy' : y=243*t^8 := by nlinarith
  refine ⟨s,t,hx,hy',by nlinarith,?_⟩
  by_contra bad
  obtain ⟨q,hq,hqs,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hx ▸ dvd_pow hqs (by decide),
    hy' ▸ dvd_mul_of_dvd_right (dvd_pow hqt (by decide)) 243⟩) hcop

/-- On the odd ramified branch, coprime factorization of the quartic
produces a binary octic, including the square class of its scale. -/
theorem odd_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (huo : Odd u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v)
    (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
      ((2*v^2-d=s^8 ∧ 2*v^2+d=243*t^8) ∨ (2*v^2+d=s^8 ∧ 2*v^2-d=243*t^8)) := by
  have lt : d<2*v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos hu (n := 8)
    nlinarith
  let L := 2*v^2-d
  let R := 2*v^2+d
  have sub : L+d=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have prod : L*R=243*u^8 := by
    change L*(2*v^2+d)=_
    nlinarith [congrArg (fun n : ℕ => n*(2*v^2+d)) sub]
  have copLR : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sum ▸ dvd_add hL hR
    have hd' : q ∣ 243*u^8 := prod ▸ dvd_mul_of_dvd_left hL R
    rcases hq.dvd_mul.mp hd with h4 | hv
    · have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (n := 2) h4
      have qe := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
      subst q
      exact ((by decide : Odd 243).mul (huo.pow (n:=8))).not_two_dvd_nat hd'
    · have hqv := hq.dvd_of_dvd_pow hv
      rcases hq.dvd_mul.mp hd' with h243 | hqu
      · have h3' : q ∣ 3 := hq.dvd_of_dvd_pow (n:=5) h243
        exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h3' ▸ hqv)
      · exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨q,hq,hq.dvd_of_dvd_pow hqu,hqv⟩) hc
  have build {x y : ℕ} (co : x.Coprime y) (hx3 : ¬ 3 ∣ x)
      (fac : x*y=243*u^8) (su : x+y=4*v^2) :
      ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
        x=s^8 ∧ y=243*t^8 := by
    obtain ⟨s,t,hs,ht,hu',cst⟩ := three_twisted_octics co hx3 fac
    have pos : 0<s ∧ 0<t := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨s,t,pos.1,pos.2,cst,hu',by rw [← hs,← ht,su]; ring,hs,ht⟩
  by_cases hL : 3 ∣ L
  · have hR : ¬ 3 ∣ R := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hL h) copLR
    obtain ⟨s,t,hs,ht,cst,eq,he,hR',hL'⟩ := build copLR.symm hR
      ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inr ⟨hR',hL'⟩⟩
  · obtain ⟨s,t,hs,ht,cst,eq,he,hL',hR'⟩ := build copLR hL prod sum
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inl ⟨hL',hR'⟩⟩

/-- At the odd ramified primitive gaps the rational square X=(s/t)² lies
on the explicit genus-two quotient Y²=X⁵+243X of a binary octic. Both
coordinates are reconstructed from the integer factors. -/
theorem odd_ramified_gap_genus_two {a b c : ℕ} (hb : 0<b) (hcop : a.Coprime c)
    (he : a^3+b^4=c^3) (h3 : 3 ∣ c-a) (ho : Odd (c-a)) :
    ∃ s t v : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ c-a=27*(s*t)^4 ∧ b=3*(s*t)*v ∧
      (2*v)^2=s^8+243*t^8 ∧
      let X := ((s:ℚ)/t)^2
      let Y := ((s:ℚ)/t)*(2*(v:ℚ)/t^4)
      Y^2=X^5+243*X := by
  have ac : a<c := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 3
    have pos := Nat.pow_pos hb (n:=4)
    omega
  obtain ⟨u,v,hu,_,cop,h | ⟨hv3,hs,curve,bval⟩⟩ := (cube_gap_quartic_covers_iff hb ac hcop).mp he
  · exact False.elim (h.2.1 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (h.2.2.1 ▸ h3)))
  have uodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact ho.not_two_dvd_nat (hs ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 27)
  obtain ⟨s,t,hs0,ht0,cst,hu',octic,_⟩ := odd_ramified_cube_gap_octic hu uodd hv3 cop curve
  refine ⟨s,t,v,hs0,ht0,cst,hu' ▸ hs,hu' ▸ bval,octic,?_⟩
  have hq : (2*(v:ℚ))^2=(s:ℚ)^8+243*(t:ℚ)^8 := by exact_mod_cast octic
  have t0 : (t:ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
  dsimp only
  field_simp [t0]
  linear_combination hq

end BealLayers

namespace BealLayers

private theorem even_twisted_octic_factors {E O k v : ℕ} (cop : E.Coprime O)
    (ho : Odd O) (fac : E*O=3888*k^8) (sum : E+O=v^2) :
    ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
  have cop16 : (16:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).pow_left 4
  have ed : 16 ∣ E := cop16.dvd_of_dvd_mul_right
    (fac ▸ show 16 ∣ 3888*k^8 from ⟨243*k^8,by ring⟩)
  obtain ⟨W,hW⟩ := ed
  have copW : W.Coprime O := cop.coprime_dvd_left (hW ▸ dvd_mul_left _ _)
  have prod : W*O=243*k^8 := by rw [hW] at fac; nlinarith
  by_cases h3 : 3 ∣ W
  · have no3 : ¬ 3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) copW
    obtain ⟨s,t,hs,ht,hk,hct⟩ := three_twisted_octics copW.symm no3 ((mul_comm ..).trans prod)
    exact ⟨s,t,hct,hk,by rw [hW,hs,ht] at sum; nlinarith⟩
  · obtain ⟨s,t,hs,ht,hk,_⟩ := three_twisted_octics copW h3 prod
    have tOdd : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact ho.not_two_dvd_nat (ht ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    obtain ⟨j,hj⟩ := tOdd
    have sq := congrArg (fun n : ℕ => (n : ZMod 16)) sum
    rw [hW,hs,ht,hj] at sq
    push_cast at sq
    rw [show (16:ZMod 16)=0 by decide,zero_mul,zero_add] at sq
    exact False.elim ((by decide : ∀ j v : ZMod 16, 243*(2*j+1)^8 ≠ v^2) _ _ sq)

/-- The ramified cover with even u has a second binary octic, with a
different coefficient at 2. The other possible distribution of the factors
2 and 3 is impossible modulo 16. -/
theorem even_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (heven : 2 ∣ u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v) (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=2*(s*t) ∧ v^2=s^8+3888*t^8 := by
  obtain ⟨k,hk⟩ := heven
  have hku : k ∣ u := hk ▸ dvd_mul_left _ _
  have hvodd : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ⟨k,hk⟩ (even_iff_two_dvd.mp e)) hc
  have hd2 : 2 ∣ d := by
    apply Nat.prime_two.dvd_of_dvd_pow (n:=2)
    have evenU : 2 ∣ 243*u^8 := dvd_mul_of_dvd_right (dvd_pow (show 2 ∣ u from ⟨k,hk⟩) (by decide)) 243
    exact (Nat.dvd_add_left evenU).mp (eqn ▸ show 2 ∣ 4*v^4 from ⟨2*v^4,by ring⟩)
  obtain ⟨W,hW⟩ := hd2
  have hQ : v^4=W^2+15552*k^8 := by rw [hk,hW] at eqn; nlinarith
  have Wodd : Odd W := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have two : 2 ∣ W^2 := dvd_pow (even_iff_two_dvd.mp e) (by decide)
    have fac : 2 ∣ 15552*k^8 := ⟨7776*k^8,by ring⟩
    exact (hvodd.pow (n:=4)).not_two_dvd_nat (hQ ▸ dvd_add two fac)
  have le : W ≤ v^2 := by
    by_contra! lt
    have hlt := Nat.pow_lt_pow_left lt (by decide : (2:ℕ)≠0)
    rw [← pow_mul] at hlt
    change v^4<W^2 at hlt
    omega
  have odd1 := Nat.odd_iff.mp Wodd
  have odd2 := Nat.odd_iff.mp (hvodd.pow (n:=2))
  have evenGap : 2 ∣ v^2-W := by omega
  obtain ⟨L,hL⟩ := evenGap
  let R := L+W
  have sum : L+R=v^2 := by dsimp [R]; omega
  have prod : L*R=3888*k^8 := by dsimp [R]; dsimp [R] at sum; nlinarith [congrArg (fun n : ℕ => n^2) sum]
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hqL,hqR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hqv := hq.dvd_of_dvd_pow (sum ▸ dvd_add hqL hqR : q ∣ v^2)
    have hd : q ∣ 3888*k^8 := prod ▸ dvd_mul_of_dvd_left hqL R
    rcases hq.dvd_mul.mp hd with h3888 | hqk
    · change q ∣ 2^4*3^5 at h3888
      rcases hq.dvd_mul.mp h3888 with h2 | h3'
      · have qt := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        exact hvodd.not_two_dvd_nat (qt ▸ hqv)
      · have qt := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h3')
        exact h3 (qt ▸ hqv)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,(hq.dvd_of_dvd_pow hqk).trans hku,hqv⟩) hc
  have found : ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
    by_cases hO : Odd R
    · exact even_twisted_octic_factors cop hO prod sum
    · have oddR : ¬R%2=1 := fun h => hO (Nat.odd_iff.mpr h)
      have oddL : Odd L := Nat.odd_iff.mpr (by omega)
      exact even_twisted_octic_factors cop.symm oddL ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
  obtain ⟨s,t,copST,hk',octic⟩ := found
  have pos : 0<s ∧ 0<t := by
    constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
  exact ⟨s,t,pos.1,pos.2,copST,hk ▸ hk' ▸ rfl,octic⟩

end BealLayers

namespace BealLayers

private theorem unramified_quartic_conic {u v d : ℕ} (hd : 0<d) (hu : Odd u)
    (h3 : ¬ 3 ∣ u) (hc : u.Coprime v) (he : 4*v^4=u^8+3*d^2) :
    ∃ P Q : ℕ, Odd P ∧ Odd Q ∧ ¬ 3 ∣ P ∧ P.Coprime (u^2) ∧
      P^2+2*(u^2)^2=3*Q^2 ∧ P^2+(u^2)^2=2*v^2 := by
  have lt : u^4<2*v^2 := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    nlinarith [Nat.pow_pos hd (n:=2)]
  let L := 2*v^2-u^4
  let R := 2*v^2+u^4
  have sub : L+u^4=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have diff : L+2*u^4=R := by dsimp [R]; omega
  have prod : L*R=3*d^2 := by
    dsimp [R]
    nlinarith [congrArg (fun z : ℕ => z*(2*v^2+u^4)) sub]
  have rOdd : Odd R := by
    obtain ⟨n,hn⟩ := hu.pow (n:=4)
    exact ⟨v^2+n,by dsimp [R]; omega⟩
  have cp : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have d1 := sum ▸ dvd_add hL hR
    have d2 := (Nat.dvd_add_iff_right hL).mpr (diff ▸ hR)
    have q2 : ¬ q ∣ 2 := fun h => rOdd.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hR)
    have q4 : ¬ q ∣ 4 := fun h => q2 (hq.dvd_of_dvd_pow (n:=2) h)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d2).resolve_left q2),
      hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d1).resolve_left q4)⟩) hc
  have u0 : (u:ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h3
  have u4 := (by decide : ∀ z : ZMod 3, z≠0 → z^4=1) _ u0
  have v0 : (v:ZMod 3) ≠ 0 := by
    intro ez
    have e := congrArg (fun z : ℕ => (z:ZMod 3)) he
    push_cast at e
    rw [ez,show (3:ZMod 3)=0 by decide,zero_mul,add_zero] at e
    exact u0 (by simpa using e.symm)
  have v2 := (by decide : ∀ z : ZMod 3, z≠0 → z^2=1) _ v0
  have r3 : 3 ∣ R := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [R]; push_cast; rw [u4,v2]; decide
  obtain ⟨G,hG⟩ := r3
  have cop : L.Coprime G := cp.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have fac : L*G=d^2 := by rw [hG] at prod; nlinarith
  obtain ⟨P,hP⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) fac
  obtain ⟨Q,hQ⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    ((mul_comm ..).trans fac)
  have Rq : R=3*Q^2 := hG.trans (congrArg (fun z : ℕ => 3*z) hQ)
  have pOdd : Odd P := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have dL : 2 ∣ L := hP ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)
    exact (hu.pow (n:=4)).not_two_dvd_nat ((Nat.dvd_add_iff_right dL).mpr (sub ▸ dvd_mul_right 2 _))
  have qOdd : Odd Q := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact rOdd.not_two_dvd_nat (Rq ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 3)
  have p3 : ¬ 3 ∣ P := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
    (hP ▸ dvd_pow h (by decide)) (Rq ▸ dvd_mul_right 3 _)) cp
  have pcu : P.Coprime u := by
    by_contra h
    obtain ⟨q,hq,hp,hh⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sub ▸ dvd_add (hP ▸ dvd_pow hp (by decide)) (dvd_pow hh (by decide : (4:ℕ)≠0))
    have q2 : ¬ q ∣ 2 := fun h => hu.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hh)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hh,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hd).resolve_left q2)⟩) hc
  refine ⟨P,Q,pOdd,qOdd,p3,pcu.pow_right 2,?_,?_⟩
  · rw [← hP, ← Rq]; nlinarith
  · rw [← hP]; nlinarith

end BealLayers

namespace BealLayers

private theorem odd_fourth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^4=1 := by
  obtain ⟨j,hj⟩ := h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z+1)^4=1) _

private theorem odd_eighth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^8=1 := by
  rw [show (8:ℕ)=4*2 by decide,pow_mul,odd_fourth_mod16 h,one_pow]

private theorem even_eighth_mod16 {w : ℕ} (h : Even w) : (w:ZMod 16)^8=0 := by
  obtain ⟨j,hj⟩ := even_iff_two_dvd.mp h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z)^8=0) _

private theorem same_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 972*m^8+s^4=n^8 ∨ n^8+s^4=972*m^8) :
    s^4+972*m^8=n^8 ∧ Even m := by
  rcases h with h | h
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have mo := Nat.not_even_iff_odd.mp ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 mo,odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact (by decide : ¬((972:ZMod 16)*1+1=1)) e
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 1+1≠972*w^8) _ e)

private theorem split_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 4*m^8+s^4=243*n^8 ∨ 243*n^8+s^4=4*m^8) :
    s^4+243*n^8=4*m^8 ∧ Odd m := by
  rcases h with h | h
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 4*w^8+1≠243*1) _ e)
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so,even_eighth_mod16 (Nat.not_odd_iff_even.mp ne)] at e
    exact (by decide : ¬((243:ZMod 16)*1+1=4*0)) e

/-- Splitting (v−s⁴)/2 and (v+s⁴)/2 gives two exclusive orientations.
Each retains t=mn, the coprime factors, the parity of both roots, and v. -/
theorem even_ramified_octic_second_split {s t v : ℕ} (ts : 0<t) (so : Odd s)
    (sv : s.Coprime v) (eqn : v^2=s^8+3888*t^8) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ t=m*n ∧ Odd n ∧
      ((Even m ∧ ¬ 3 ∣ n ∧ s^4+972*m^8=n^8 ∧ v=n^8+972*m^8) ∨
       (Odd m ∧ ¬ 3 ∣ m ∧ s^4+243*n^8=4*m^8 ∧ v=4*m^8+243*n^8)) := by
  have lt : s^4<v := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos ts (n:=8)
    nlinarith
  have vo : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have hd := dvd_pow (even_iff_two_dvd.mp e) (by decide : (2:ℕ)≠0)
    have hd' : 2 ∣ 3888*t^8 := ⟨1944*t^8,by ring⟩
    exact (so.pow (n:=8)).not_two_dvd_nat ((Nat.dvd_add_left hd').mp (eqn ▸ hd))
  have o := Nat.odd_iff.mp vo
  have os := Nat.odd_iff.mp (so.pow (n:=4))
  obtain ⟨L,hL⟩ := (show 2 ∣ v-s^4 by omega)
  let R := L+s^4
  have sum : L+R=v := by dsimp [R]; omega
  have mul : L*R=972*t^8 := by dsimp [R] at sum ⊢; rw [←sum] at eqn; nlinarith
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hl,hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hl).mpr hr),sum ▸ dvd_add hl hr⟩) sv
  obtain ⟨E,O,co,hO,prod,total,dirs⟩ : ∃ E O : ℕ, E.Coprime O ∧ Odd O ∧
      E*O=972*t^8 ∧ E+O=v ∧ (E+s^4=O ∨ O+s^4=E) := by
    by_cases oddR : Odd R
    · exact ⟨L,R,cop,oddR,mul,sum,Or.inl rfl⟩
    · have eo := mt Nat.odd_iff.mpr oddR
      exact ⟨R,L,cop.symm,Nat.odd_iff.mpr (by omega),(mul_comm ..).trans mul,
        (add_comm ..).trans sum,Or.inr rfl⟩
  have cop4 : (4:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hO.not_two_dvd_nat).pow_left 2
  obtain ⟨W,hW⟩ := cop4.dvd_of_dvd_mul_right
    (prod ▸ show 4 ∣ 972*t^8 from ⟨243*t^8,by ring⟩)
  have cp := co.coprime_dvd_left (hW ▸ dvd_mul_left _ _ : W ∣ E)
  have fac : W*O=243*t^8 := by rw [hW] at prod; nlinarith
  by_cases h3 : 3 ∣ W
  · have n3 : ¬3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) cp
    obtain ⟨n,m,On,Wm,tnm,nm⟩ := three_twisted_octics cp.symm n3 ((mul_comm ..).trans fac)
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide))
    have Em : E=972*m^8 := by rw [hW,Wm]; ring
    rw [Em,On] at dirs total
    have orien := same_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,nm.symm,tnm.trans (mul_comm ..),no,Or.inl ⟨orien.2,
      fun d => n3 (On ▸ dvd_pow d (by decide)),orien.1,by omega⟩⟩
  · obtain ⟨m,n,Wm,On,tmn,mn⟩ := three_twisted_octics cp h3 fac
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    have Em : E=4*m^8 := hW.trans (congrArg (fun n => 4*n) Wm)
    rw [Em,On] at dirs total
    have orien := split_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,mn,tmn,no,Or.inr ⟨orien.2,
      fun d => h3 (Wm ▸ dvd_pow d (by decide)),orien.1,total.symm⟩⟩

end BealLayers


namespace BealLayers

private theorem diagonal_split_octics {L R N:ℕ} (hc:L.Coprime R)
    (h3:¬3∣L) (he:L*R=243*N^8) :
    ∃ a b:ℕ, L=a^8 ∧ R=243*b^8 ∧ N=a*b ∧ a.Coprime b := by
  have hp := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 5
  have hd : 243 ∣ R := hp.dvd_of_dvd_mul_left (he ▸ dvd_mul_right 243 _)
  obtain ⟨t,ht⟩ := hd
  have hct := hc.coprime_dvd_right (ht ▸ dvd_mul_left t 243)
  have h : L*t=N^8 := by rw [ht] at he; nlinarith
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hct.gcd_eq_one) h
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hct.symm.gcd_eq_one)
    ((mul_comm ..).trans h)
  refine ⟨a,b,ha,by rw [ht,hb],?_,?_⟩
  · apply (Nat.pow_left_inj (by decide : (8:ℕ)≠0)).mp
    rw [mul_pow,←ha,←hb,h]
  · rwa [ha,hb,Nat.coprime_pow_left_iff (by decide : 0<8),
      Nat.coprime_pow_right_iff (by decide : 0<8)] at hct

private theorem diagonal_double_split {A M N:ℕ} (hN:0<N) (hmn:M.Coprime N)
    (ho:Odd A) (hm3:¬3∣M) (ha3:¬3∣A) (he:A^4+243*N^8=4*M^4) :
    ∃ a b:ℕ, a.Coprime b ∧ N=a*b ∧ a^8+A^2=2*M^2 ∧ 2*M^2+A^2=243*b^8 := by
  have hlt : A^2<2*M^2 := by
    by_contra! h
    have hz := Nat.pow_le_pow_left h 2
    nlinarith only [he,hz,Nat.pow_pos (n:=8) hN]
  have hac : A.Coprime M := by
    apply Nat.coprime_of_dvd
    intro q hq hA hM
    have hrr : q∣4*M^4 := dvd_mul_of_dvd_right (dvd_pow hM (by decide)) 4
    have hh := (Nat.dvd_add_right (dvd_pow hA (by decide : (4:ℕ)≠0))).mp (he ▸ hrr)
    rcases hq.dvd_mul.mp hh with hq3|hqn
    · have hd := hq.dvd_of_dvd_pow (show q∣3^5 from hq3)
      exact hm3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd ▸ hM)
    · exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hM (hq.dvd_of_dvd_pow hqn)) hmn
  let L := 2*M^2-A^2
  let R := 2*M^2+A^2
  have hL : L+A^2=2*M^2 := Nat.sub_add_cancel hlt.le
  have hR : R=2*M^2+A^2 := rfl
  have prod : L*R=243*N^8 := by
    rw [hR]; nlinarith only [he,congrArg (fun t:ℕ => t*(2*M^2+A^2)) hL]
  have oddL : ¬2∣L := by have hh := (ho.pow (n:=2)).not_two_dvd_nat; omega
  have cop : L.Coprime R := by
    apply Nat.coprime_of_dvd
    intro q hq hqL hqR
    have q2 : ¬q∣2 := fun h => oddL ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hqL)
    have d : q ∣ 2*A^2 := by
      have dif : R-L=2*A^2 := by omega
      exact dif ▸ Nat.dvd_sub hqR hqL
    have su : q ∣ 4*M^2 := by
      have sum : L+R=4*M^2 := by omega
      exact sum ▸ dvd_add hqL hqR
    have qA := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d).resolve_left q2)
    have qM := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp su).resolve_left (fun h => q2
      (hq.dvd_of_dvd_pow (show q∣2^2 from h))))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qA qM) hac
  have left3 : ¬3∣L := by
    intro hd
    have hZ := congrArg (fun t:ℕ => (t:ZMod 3)) hL
    push_cast at hZ
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add] at hZ
    have hAm : (A:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ 3).mp ha3
    have hMm : (M:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ 3).mp hm3
    exact (by decide : ∀ a m : ZMod 3, a≠0 → m≠0 → a^2 ≠ 2*m^2) _ _ hAm hMm hZ
  obtain ⟨a,b,ha,hb,hn,hc⟩ := diagonal_split_octics cop left3 prod
  exact ⟨a,b,hc,hn,by omega,by omega⟩

private theorem diagonal_mod_seventeen {a c d m : ℕ} (cd:c.Coprime d)
    (h1:c^8+243*d^8=4*m^2) (h2:2*a^4+c^8=243*d^8) : False := by
  have hX := congrArg (fun t:ℕ => (t:ZMod 17)) h1
  have hY := congrArg (fun t:ℕ => (t:ZMod 17)) h2
  push_cast at hX hY
  have h8 : ∀ z:ZMod 17, z^8=0 ∨ z^8=1 ∨ z^8= -1 := by decide
  have hc8 := h8 c
  have hd8 := h8 d
  rcases hc8 with hc|hc|hc <;> rcases hd8 with hd|hd|hd <;> rw [hc,hd] at hX hY
  · have zer : ∀ z:ZMod 17, z^8=0 → z=0 := by decide
    have hc' : 17∣c := (ZMod.natCast_eq_zero_iff _ _).mp (zer _ hc)
    have hd' : 17∣d := (ZMod.natCast_eq_zero_iff _ _).mp (zer _ hd)
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<17) hc' hd') cd
  all_goals first
    | exact (by decide : ∀ w:ZMod 17, _ ≠ 4*w^2) _ hX
    | exact (by decide : ∀ w:ZMod 17, 2*w^4+_ ≠ _) _ hY

/-- The ramified diagonal cover of the primitive cubic/quartic/cubic
signature is empty. Two coprime splittings produce incompatible eighth,
fourth and square residues modulo seventeen. -/
theorem ramified_diagonal_impossible {s m n : ℕ} (hn : 0<n) (hmn : m.Coprime n)
    (hs : Odd s) (hm3 : ¬ 3 ∣ m) (hs3 : ¬ 3 ∣ s) :
    s^4 + 3*(3*n^2)^4 ≠ 4*(m^2)^4 := by
  intro h
  have he : s^4+243*n^8=4*(m^2)^4 := by nlinarith only [h]
  obtain ⟨a,b,hab,hnab,hsub,hadd⟩ := diagonal_double_split hn (hmn.pow_left 2) hs
    (fun h => hm3 (Nat.prime_three.dvd_of_dvd_pow h)) hs3 he
  have hb : 0<b := by
    by_contra! hz
    have hh : b=0 := by omega
    rw [hh,mul_zero] at hnab
    omega
  have haodd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro hv
    have hd := dvd_pow (even_iff_two_dvd.mp hv) (by decide : (8:ℕ)≠0)
    exact (hs.pow (n:=2)).not_two_dvd_nat (by omega)
  have ha3 : ¬3∣a := by
    intro ha
    have hL := congrArg (fun t:ℕ => (t:ZMod 3)) hsub
    push_cast at hL
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr ha,zero_pow (by decide),zero_add] at hL
    have m0 := mt (ZMod.natCast_eq_zero_iff m 3).mp hm3
    have s0 := mt (ZMod.natCast_eq_zero_iff s 3).mp hs3
    exact (by decide : ∀ S M:ZMod 3, S≠0 → M≠0 → S^2 ≠ 2*(M^2)^2) _ _ s0 m0 hL
  have hh : (a^2)^4+243*b^8=4*m^4 := by nlinarith only [hsub,hadd]
  obtain ⟨c,d,hcd,_,hminus,hplus⟩ := diagonal_double_split hb
    (hmn.coprime_dvd_right (hnab ▸ dvd_mul_left b a)) (haodd.pow (n:=2)) hm3
    (fun h => ha3 (Nat.prime_three.dvd_of_dvd_pow h)) hh
  exact diagonal_mod_seventeen hcd (by nlinarith only [hminus,hplus])
    (by nlinarith only [hminus,hplus])

end BealLayers


namespace BealLayers

private theorem conic_split_three {a b c:ℕ} (hc:a.Coprime b) (he:a*b=3*c^2)
    (h3:3∣b) : ∃ s t:ℕ, a=s^2 ∧ b=3*t^2 := by
  obtain ⟨b',hb⟩ := h3
  have hcop := hc.coprime_dvd_right (hb ▸ dvd_mul_left b' 3)
  have h : a*b'=c^2 := by rw [hb] at he; nlinarith
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) h
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans h)
  exact ⟨s,t,hs,by rw [hb,ht]⟩

private theorem square_conic_three_factors {P u v Q:ℕ} (hu:0<u) (hodd:Odd P)
    (hc:P.Coprime (u^2)) (h1:P^2+2*(u^2)^2=3*Q^2) (h2:P^2+(u^2)^2=2*v^2) :
    ∃ a b:ℕ, 0<b ∧ 4*v=3*a^2+b^2 ∧ (2*P+b^2=3*a^2 ∨ 2*P+3*a^2=b^2) := by
  have hlt : P<2*v := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    nlinarith only [hp,h2,Nat.pow_pos (n:=4) hu,Nat.zero_le (v^2)]
  let L := 2*v-P
  let R := 2*v+P
  have hL : L+P=2*v := Nat.sub_add_cancel hlt.le
  have hR : R=2*v+P := rfl
  have hd : R-L=2*P := by omega
  have hs : L+R=4*v := by omega
  have hpv : P.Coprime v := by
    apply Nat.coprime_of_dvd
    intro q hq hp hv
    have hrr : q∣2*v^2 := dvd_mul_of_dvd_right (dvd_pow hv (by decide)) 2
    have hU := (Nat.dvd_add_right (dvd_pow hp (by decide : (2:ℕ)≠0))).mp (h2 ▸ hrr)
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hp (hq.dvd_of_dvd_pow hU)) hc
  have cop : L.Coprime R := by
    apply Nat.coprime_of_dvd
    intro q hq hqL hqR
    have hLo : ¬2∣L := by have ho := hodd.not_two_dvd_nat; omega
    have q2 : ¬q∣2 := fun h => hLo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hqL)
    have qP := (hq.dvd_mul.mp (hd ▸ Nat.dvd_sub hqR hqL)).resolve_left q2
    have qv := (hq.dvd_mul.mp (hs ▸ dvd_add hqL hqR)).resolve_left
      (fun h => q2 (hq.dvd_of_dvd_pow (show q∣2^2 from h)))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qP qv) hpv
  have prod : L*R=3*Q^2 := by
    rw [hR]; nlinarith only [h1,h2,congrArg (fun t:ℕ => t*(2*v+P)) hL]
  have h3 := Nat.prime_three.dvd_mul.mp (show 3∣L*R from prod ▸ dvd_mul_right _ _)
  rcases h3 with h3|h3
  · obtain ⟨b,a,hb,ha⟩ := conic_split_three cop.symm ((mul_comm ..).trans prod) h3
    refine ⟨a,b,?_,by omega,Or.inr (by omega)⟩
    by_contra! hb0; have : b=0 := by omega
    rw [this] at hb; norm_num at hb; omega
  · obtain ⟨b,a,hb,ha⟩ := conic_split_three cop prod h3
    refine ⟨a,b,?_,by omega,Or.inl (by omega)⟩
    by_contra! hb0; have : b=0 := by omega
    rw [this] at hb; norm_num at hb; omega

/-- On the primitive intersection of the two conics, a square in the
middle coordinate forces the diagonal. This homogenizes Meyl's
factorization and uses Fermat's theorem on two fourth powers and a square. -/
theorem unramified_square_conic_rigid {P u v Q:ℕ} (hu:0<u) (hodd:Odd P)
    (hc:P.Coprime (u^2)) (h1:P^2+2*(u^2)^2=3*Q^2) (h2:P^2+(u^2)^2=2*v^2) :
    v=u^2 := by
  obtain ⟨a,b,hb,hs,hd⟩ := square_conic_three_factors hu hodd hc h1 h2
  have hdisc : (3*(a:ℤ)^2-3*(b:ℤ)^2)^2=8*((b:ℤ)^4-(u:ℤ)^4) := by
    have norm : (P:ℤ)^2+((u:ℤ)^2)^2=2*(v:ℤ)^2 := by exact_mod_cast h2
    have sum : 4*(v:ℤ)=3*(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast hs
    have hh := congrArg (fun t:ℤ => t^2) sum
    rcases hd with hd|hd
    · have m : 2*(P:ℤ)+(b:ℤ)^2=3*(a:ℤ)^2 := by exact_mod_cast hd
      have diff : 2*(P:ℤ)=3*(a:ℤ)^2-(b:ℤ)^2 := by linarith only [m]
      have d := congrArg (fun t:ℤ => t^2) diff
      linarith only [norm,hh,d]
    · have m : 2*(P:ℤ)+3*(a:ℤ)^2=(b:ℤ)^2 := by exact_mod_cast hd
      have diff : 2*(P:ℤ)=(b:ℤ)^2-3*(a:ℤ)^2 := by linarith only [m]
      have d := congrArg (fun t:ℤ => t^2) diff
      linarith only [norm,hh,d]
  let T := 3*(a:ℤ)^2-3*(b:ℤ)^2
  have hT : T^2=8*((b:ℤ)^4-(u:ℤ)^4) := hdisc
  have flt : T^4+(4*(b:ℤ)*u)^4=(8*((b:ℤ)^4+(u:ℤ)^4))^2 := by
    rw [show T^4=(T^2)^2 by ring,hT]; ring
  have hzero : T=0 := by by_contra hz; exact not_fermat_42 hz (by positivity) flt
  have ab : a^2=b^2 := by
    have ht : (a:ℤ)^2=(b:ℤ)^2 := by dsimp [T] at hzero; linarith only [hzero]
    exact_mod_cast ht
  have ub : b^4=u^4 := by
    rw [hzero] at hT
    have ht : (b:ℤ)^4=(u:ℤ)^4 := by linarith only [hT]
    exact_mod_cast ht
  have bu := (Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp ub
  rw [ab,bu] at hs
  omega

end BealLayers


namespace BealLayers

/-- The primitive odd unramified cover has just the diagonal possibility.
This formulation applies to either sign of the lower cube. -/
theorem unramified_quartic_cover_rigid {u v d:ℕ} (hu:0<u) (hd:0<d) (uo:Odd u)
    (u3:¬3∣u) (co:u.Coprime v) (eq:4*v^4=u^8+3*d^2) : d=u^4 := by
  obtain ⟨P,Q,Po,_,_,Cop,conic,norm⟩ := unramified_quartic_conic hd uo u3 co eq
  have vEq := unramified_square_conic_rigid hu Po Cop conic norm
  rw [vEq] at eq
  have dsq : d^2=(u^4)^2 := by nlinarith only [eq]
  exact (Nat.pow_left_inj (by decide : (2:ℕ)≠0)).mp dsq

/-- The primitive ramified octic cover is empty for every value of d. -/
theorem ramified_quartic_cover_empty {u v d:ℕ} (hu:0<u) (v3:¬3∣v)
    (co:u.Coprime v) : 4*v^4≠d^2+243*u^8 := by
  intro eqn
  rcases Nat.even_or_odd u with ue|uo
  · have ud := even_iff_two_dvd.mp ue
    obtain ⟨s,t,hs,ht,_,uk,oct⟩ := even_ramified_cube_gap_octic hu ud v3 co eqn
    have sv : s.Coprime v := co.coprime_dvd_left
      (uk ▸ dvd_mul_of_dvd_right (dvd_mul_right s t) 2)
    have vo := Nat.not_even_iff_odd.mp (fun e : Even v =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ud (even_iff_two_dvd.mp e)) co)
    have so : Odd s := by
      apply Nat.not_even_iff_odd.mp
      intro e
      have dd := dvd_pow (even_iff_two_dvd.mp e) (by decide : (8:ℕ)≠0)
      exact (vo.pow (n:=2)).not_two_dvd_nat
        (oct ▸ dvd_add dd (show 2∣3888*t^8 from ⟨1944*t^8,by ring⟩))
    have s3 : ¬3∣s := by
      intro h
      apply v3 (Nat.prime_three.dvd_of_dvd_pow (n:=2) ?_)
      exact oct ▸ dvd_add (dvd_pow h (by decide)) (show 3∣3888*t^8 from ⟨1296*t^8,by ring⟩)
    obtain ⟨m,n,mp,np,mn,_,_,left|right⟩ := even_ramified_octic_second_split ht so sv oct
    · obtain ⟨_,_,h,_⟩ := left
      exact no_three_square_between_quartics (x:=n^2) (y:=s) (z:=18*m^4)
        (by positivity) hs (by positivity) (by nlinarith only [h])
    · obtain ⟨_,m3,h,_⟩ := right
      exact ramified_diagonal_impossible np mn so m3 s3 (by nlinarith only [h])
  · obtain ⟨s,t,_,_,_,ust,oct,_⟩ := odd_ramified_cube_gap_octic hu uo v3 co eqn
    rw [ust] at uo
    obtain ⟨so,hto⟩ := Nat.odd_mul.mp uo
    obtain ⟨j,hj⟩ := so
    obtain ⟨k,hk⟩ := hto
    have h := congrArg (fun n:ℕ => (n:ZMod 32)) oct
    rw [hj,hk] at h; push_cast at h
    have odd8 : ∀ t:ZMod 32, (2*t+1)^8=1 := by decide
    rw [odd8,odd8] at h
    exact (by decide : ∀ z:ZMod 32, z^2≠1+243*1) _ h

/-- Primitive positive cubes cannot differ by a fourth power. -/
theorem primitive_cubic_quartic_difference {a b c:ℕ} (ha:0<a) (hb:0<b) (co:a.Coprime c) :
    a^3+b^4≠c^3 := by
  intro eqn
  have ac : a<c := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    have hp := Nat.pow_pos (n:=4) hb
    omega
  obtain ⟨u,v,hu,_,uv,⟨uo,u3,gap,curve,_⟩|⟨v3,_,curve,_⟩⟩ :=
    (cube_gap_quartic_covers_iff hb ac co).mp eqn
  · have r := unramified_quartic_cover_rigid hu (by omega) uo u3 uv curve
    omega
  · exact ramified_quartic_cover_empty hu v3 uv curve

end BealLayers



/-! Descent for the positive sum-of-two-cubes chamber. The two factors
are s=a+b and F=a²−ab+b²; using b=a+d keeps every calculation in ℕ. -/

namespace BealLayers

private theorem sum_fourth_factor {s f c : ℕ} (hc : s.Coprime f) (eq : s*f=c^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ c=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) eq
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one)
    ((mul_comm ..).trans eq)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp ?_⟩
  rw [mul_pow,←hu,←hv,eq]

set_option maxHeartbeats 1500000 in
/-- For strictly ordered positive inputs, a primitive fourth power
equal to a sum of cubes produces the same two quartic covers as the
difference-of-cubes chamber. Here d=b−a and s=a+b. -/
theorem cube_sum_quartic_covers {a b c : ℕ} (ha : 0<a) (ab : a<b) (cop : a.Coprime b)
    (eq : a^3+b^3=c^4) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u.Coprime v ∧
      ((Odd u ∧ ¬3∣u ∧ a+b=u^4 ∧ 4*v^4=u^8+3*(b-a)^2 ∧ c=u*v) ∨
       (¬3∣v ∧ a+b=27*u^4 ∧ 4*v^4=(b-a)^2+243*u^8 ∧ c=3*u*v)) := by
  let d := b-a
  let s := a+b
  let F := a^2+a*d+d^2
  have bd : b=a+d := by dsimp [d]; omega
  have hd : 0<d := Nat.sub_pos_of_lt ab
  have hs : 0<s := by dsimp [s]; omega
  have hc : 0<c := by
    by_contra! h
    have hh := Nat.pow_pos ha (n:=3)
    rw [show c=0 by omega] at eq; simp at eq; omega
  have sf : s*F=c^4 := by
    dsimp [s,F]; rw [bd] at eq ⊢; nlinarith
  have rel : F+3*a*s=3*a^2+s^2 := by dsimp [s,F]; rw [bd]; ring
  have cv : 4*F=s^2+3*d^2 := by dsimp [s,F]; rw [bd]; ring
  have ac : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,(Nat.dvd_add_iff_right hqa).mpr hqs⟩) cop
  have shared (q : ℕ) (hq : q.Prime) (hqs : q∣s) (hqf : q∣F) : q=3 := by
    have ht : q∣3*a^2+s^2 := rel ▸ dvd_add hqf (dvd_mul_of_dvd_right hqs _)
    have tmp := (Nat.dvd_add_left (dvd_pow hqs (by decide : (2:ℕ)≠0))).mp ht
    rcases hq.dvd_mul.mp tmp with q3|qa
    · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp q3
    · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq.dvd_of_dvd_pow qa,hqs⟩) ac)
  by_cases h3 : 3∣s
  · obtain ⟨k,hk⟩ := h3
    have h3s : 3∣s := ⟨k,hk⟩
    have h3f : 3∣F := by
      have hdiv : 3∣3*a^2+s^2 := dvd_add (dvd_mul_right _ _) (dvd_pow h3s (by decide))
      rw [←rel] at hdiv
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h3s (3*a))).mp hdiv
    obtain ⟨G,hG⟩ := h3f
    have hrel : G+3*a*k=a^2+3*k^2 := by rw [hk,hG] at rel; nlinarith
    have n3 : ¬3∣G := by
      intro dd
      have hg : 3∣a^2+3*k^2 := hrel ▸ dvd_add dd (show 3∣3*a*k from ⟨a*k,by ring⟩)
      have qa := (by decide : Nat.Prime 3).dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_right _ _)).mp hg)
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) qa h3s) ac
    have cp : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply n3
      have q3 : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hqt|hqs
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqt
        · exact shared q hq hqs (hG ▸ dvd_mul_of_dvd_right hqg _)
      exact q3 ▸ hqg
    have fac : (3*s)*G=c^4 := by rw [←sf,hG]; ring
    obtain ⟨U,v,hU,hv,hc'⟩ := sum_fourth_factor cp fac
    obtain ⟨u,hu⟩ := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hU ▸ dvd_mul_right 3 s)
    have su : s=27*u^4 := by rw [hu] at hU; nlinarith
    have pos : 0<u ∧ 0<v := by
      rw [hu] at hc'
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    have co : u.Coprime v := by
      rw [hU,hv] at cp
      have cp'' : U.Coprime v := by
        simpa only [Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] using cp
      exact cp''.coprime_dvd_left (hu ▸ dvd_mul_left _ _)
    refine ⟨u,v,pos.1,pos.2,co,Or.inr ⟨fun h => n3 (hv ▸ dvd_pow h (by decide)),su,?_,?_⟩⟩
    · change 4*v^4=d^2+243*u^8
      rw [su,hG,hv] at cv; nlinarith
    · rw [hc',hu]
  · have cp : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared q hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hc'⟩ := sum_fourth_factor cp sf
    have n3 : ¬3∣u := fun h => h3 (hu ▸ dvd_pow h (by decide))
    have co : u.Coprime v := by
      rw [hu,hv] at cp
      simpa only [Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] using cp
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    have curve : 4*v^4=u^8+3*d^2 := by rw [hu,hv] at cv; nlinarith
    have uo : Odd u := by
      apply Nat.not_even_iff_odd.mp
      intro ev
      obtain ⟨k,hk⟩ := even_iff_two_dvd.mp ev
      have eu : 2∣u := ⟨k,hk⟩
      have vo : Odd v := Nat.not_even_iff_odd.mp (fun e =>
        (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) eu (even_iff_two_dvd.mp e)) co)
      have es : 2∣s := hu ▸ dvd_pow eu (by decide)
      have ed : 2∣d := by
        have hsd : s=2*a+d := by dsimp [s]; rw [bd]; ring
        exact (Nat.dvd_add_iff_right (dvd_mul_right 2 a)).mpr (hsd ▸ es)
      obtain ⟨t,ht⟩ := ed
      have tpos : 0<t := by omega
      apply no_even_unramified_quartic_cover tpos
        (co.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo (fun h => n3 (hk ▸ dvd_mul_of_dvd_right h 2))
      rw [ht,hk] at curve; nlinarith
    exact ⟨u,v,pos.1,pos.2,co,Or.inl ⟨uo,n3,hu,curve,hc'⟩⟩

end BealLayers

namespace BealLayers

private theorem ordered_cube_sum_impossible {a b c : ℕ} (ha : 0<a) (ab : a<b)
    (cop : a.Coprime b) : a^3+b^3≠c^4 := by
  intro h
  obtain ⟨u,v,hu,_,uv,⟨uo,u3,s,curve,_⟩|⟨v3,_,curve,_⟩⟩ := cube_sum_quartic_covers ha ab cop h
  · have d := unramified_quartic_cover_rigid hu (Nat.sub_pos_of_lt ab) uo u3 uv curve
    omega
  · exact ramified_quartic_cover_empty hu v3 uv curve

/-- A fourth power cannot be the sum of two positive coprime cubes. -/
theorem primitive_cubic_quartic_sum {a b c : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) :
    a^3+b^3≠c^4 := by
  rcases lt_trichotomy a b with ab|rfl|ba
  · exact ordered_cube_sum_impossible ha ab cop
  · have one : a=1 := by simpa using cop
    subst a
    intro h
    norm_num at h
    by_cases hc : 2≤c
    · have cl := Nat.pow_le_pow_left hc 4; norm_num at cl; omega
    · interval_cases c <;> norm_num at h
  · rw [add_comm]; exact ordered_cube_sum_impossible hb ba cop.symm

/-- All primitive signed integer solutions of x³+y³=z⁴ have a zero coordinate. -/
theorem signed_primitive_cubic_quartic {x y z : ℤ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (cop : x.natAbs.Coprime y.natAbs) : x^3+y^3≠z^4 := by
  intro eqn
  have pos (t : ℤ) (nz : t≠0) : 0<t.natAbs := Int.natAbs_pos.mpr nz
  have sg (t : ℤ) : t=(t.natAbs:ℤ) ∨ t= -(t.natAbs:ℤ) := by omega
  have z4 : z^4=(z.natAbs:ℤ)^4 := by
    rcases sg z with h|h
    · exact congrArg (fun t:ℤ => t^4) h
    · calc
        z^4 = (-(z.natAbs:ℤ))^4 := congrArg (fun t:ℤ => t^4) h
        _ = _ := by ring
  rw [z4] at eqn
  have ax := pos x hx
  have ay := pos y hy
  have az := pos z hz
  rcases sg x with ex|ex <;> rcases sg y with ey|ey <;> rw [ex,ey] at eqn
  · exact primitive_cubic_quartic_sum ax ay cop (by exact_mod_cast eqn)
  · apply primitive_cubic_quartic_difference ay az cop.symm
    exact_mod_cast (show (y.natAbs:ℤ)^3+(z.natAbs:ℤ)^4=(x.natAbs:ℤ)^3 by nlinarith only [eqn])
  · apply primitive_cubic_quartic_difference ax az cop
    exact_mod_cast (show (x.natAbs:ℤ)^3+(z.natAbs:ℤ)^4=(y.natAbs:ℤ)^3 by nlinarith only [eqn])
  · have p : (0:ℤ)<(z.natAbs:ℤ)^4 := by positivity
    have u : (0:ℤ)≤(x.natAbs:ℤ)^3 := by positivity
    have v : (0:ℤ)≤(y.natAbs:ℤ)^3 := by positivity
    nlinarith only [eqn,p,u,v]

end BealLayers

namespace BealLayers.LocalGlobal

/-- A positive primitive cubic perfect power of exponent at least three
has a complementary linear factor whose size grows with the fourth power
of the 3-primary layer. -/
theorem cubic_ramified_uniform_cofactor {U V C r t M : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (tg : 2≤t) (lf : U+V=3^t*M) (rg : 3≤r)
    (eq : U^3+V^3=C^r) : (3*(3^(t-1))^2)^2 < 32*M := by
  have cp : 0<C := by
    by_contra! h
    rw [Nat.le_zero.mp h, zero_pow (by omega : r ≠ 0)] at eq
    have hp := Nat.pow_pos up (n:=3)
    omega
  have no3 : ¬3∣r := by
    rintro ⟨s,hs⟩
    apply fermatLastTheoremThree U V (C^s) up.ne' vp.ne' (pow_ne_zero _ cp.ne')
    rw [eq,hs,mul_comm 3 s,pow_mul]
  have no4 : ¬4∣r := by
    rintro ⟨s,hs⟩
    apply BealLayers.primitive_cubic_quartic_sum up vp co (c:=C^s)
    rw [eq,hs,mul_comm 4 s,pow_mul]
  obtain ⟨m,mg,mr,m2⟩ : ∃ m : ℕ, (1 < m) ∧ (m ∣ r) ∧ ¬ (2 ∣ m) := by
    by_cases even : 2∣r
    · obtain ⟨s,hs⟩ := even
      exact ⟨s,by omega,hs ▸ dvd_mul_left _ _,by omega⟩
    · exact ⟨r,by omega,dvd_rfl,even⟩
  obtain ⟨p,pp,pm⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have pr := pm.trans mr
  have pg : 5≤p := by
    have two : p≠2 := fun h => m2 (h ▸ pm)
    have three : p≠3 := fun h => no3 (h ▸ pr)
    have := pp.two_le
    have := Nat.odd_iff.mp (pp.odd_of_ne_two two)
    omega
  let K := 3*(3^(t-1))^2
  have h := cubic_ramified_cofactor_growth up vp co (by omega : 1≤t) lf
    (by omega : 0<r) eq pp pg pr
  change K^(p-1) < 4^p*M^2 at h
  have jg : 3≤3^(t-1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤t-1 by omega)
  have kg : 4≤K := by dsimp [K]; nlinarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le pg
  rw [show 5+k-1=4+k by omega,pow_add K 4 k,pow_add 4 5 k] at h
  have bound : K^4*4^k < (4^5*M^2)*4^k := calc
    _ ≤ K^4*K^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left kg _)
    _ < _ := h.trans_eq (by ring)
  have fourth : K^4 < 4^5*M^2 := Nat.lt_of_mul_lt_mul_right bound
  have square : (K^2)^2 < (32*M)^2 := by nlinarith only [fourth]
  exact (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp square

/-- At t=3 the bound requires M to be at least 1846. -/
theorem cubic_twenty_seven_cofactor {U V C r M : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (lf : U+V=27*M) (rg : 3≤r)
    (eq : U^3+V^3=C^r) : 1846≤M := by
  have e := cubic_ramified_uniform_cofactor (t:=3) up vp co (by decide) lf rg eq
  norm_num at e
  omega

end BealLayers.LocalGlobal
