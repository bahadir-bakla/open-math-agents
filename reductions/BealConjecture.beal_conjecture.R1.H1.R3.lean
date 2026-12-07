import OMAReductions.R_BealConjecture_beal_conjecture_R1
import Mathlib

/-! When the output has an eleventh root, two residue-character
conditions exclude whole families of bases and factored summands. -/
namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R3

def H1 : Prop := ∀ A B i j C r:ℕ, 0 < j → 11∣r →
    ((A≡899 [MOD 4577] ∧ B≡598 [MOD 4577]) ∨
     ((A≡39 [MOD 1541] ∧ B≡6901 [MOD 1541]) ∨
       ((B:ZMod 67)=0 ∧ (B:ZMod 23)=1 ∧ (A:ZMod 67)^6≠0 ∧ (A:ZMod 67)^6≠1 ∧ (A:ZMod 23)^11=1)) ∨
     (∃ s t:ℕ, s.Prime ∧ (B:ZMod s)=0 ∧ (¬∃ u:ZMod s, u^11=(A:ZMod s)) ∧
       (A:ZMod t)^11=1 ∧ (B:ZMod t)=1 ∧ ¬∃ u:ZMod t, u^11=2) ∨
     ∃ a b c d:ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
       A^i=331^a*353^b ∧ B^j=397^c*463^d) → A^i+B^j≠C^r

def H2 : Prop := ∀ P Q R x y z:ℕ, P≠0 → Q≠0 → R≠0 →
    (2 < x ∧ x.Prime) → (2 < y ∧ y.Prime) → (2 < z ∧ z.Prime) → P^x+Q^y=R^z →
    (let excluded := fun (A B i j:ℕ) => (A≡899 [MOD 4577] ∧ B≡598 [MOD 4577]) ∨
     ((A≡39 [MOD 1541] ∧ B≡6901 [MOD 1541]) ∨
       ((B:ZMod 67)=0 ∧ (B:ZMod 23)=1 ∧ (A:ZMod 67)^6≠0 ∧ (A:ZMod 67)^6≠1 ∧ (A:ZMod 23)^11=1)) ∨
     (∃ s t:ℕ, s.Prime ∧ (B:ZMod s)=0 ∧ (¬∃ u:ZMod s, u^11=(A:ZMod s)) ∧
       (A:ZMod t)^11=1 ∧ (B:ZMod t)=1 ∧ ¬∃ u:ZMod t, u^11=2) ∨
     ∃ a b c d:ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
       A^i=331^a*353^b ∧ B^j=397^c*463^d
     (11∣z ∨ ∃ T:ℕ, R=T^11) → ¬excluded P Q x y ∧ ¬excluded Q P y x) →
    ∃ p:ℕ, p.Prime ∧ p∣P ∧ p∣Q ∧ p∣R

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1.H1 := by
  intro obstruction remaining P Q R x y z pn qn rn xp yp zp eq
  apply remaining P Q R x y z pn qn rn xp yp zp eq
  dsimp only
  intro divides
  have power : ∃ T:ℕ, P^x+Q^y=T^11 := by
    rcases divides with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact ⟨R^u,by rw [eq,Nat.mul_comm 11 u,pow_mul]⟩
    · exact ⟨u^z,eq.trans (pow_right_comm ..)⟩
  obtain ⟨T,root⟩ := power
  constructor
  · intro bad
    exact obstruction P Q x y T 11 (by have := yp.1; omega) (dvd_refl 11) bad root
  · intro bad
    exact obstruction Q P y x T 11 (by have := xp.1; omega) (dvd_refl 11) bad ((Nat.add_comm _ _).trans root)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R3
