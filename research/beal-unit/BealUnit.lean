import Catalan.Final.Assembly

/-!
The dependency is Yao Xu's formalization of Mihăilescu's theorem, from
cadamcat/catalan-lean4, commit 4bf1f742eb341decbdfc59ec56e1616f4d13e33b.
It uses Lean 4.33.1 and the same Mathlib revision as the Beal platform.
-/
namespace BealLayers

/-- The complete positive unit-input face, with no restriction on the
prime factors of either base or either remaining exponent. -/
theorem no_unit_input {b c j r : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hj : 2 ≤ j) (hr : 3 ≤ r) : 1 + b^j ≠ c^r := by
  intro h
  have hd : c^r - b^j = 1 := by omega
  obtain ⟨hr2, _, _, _⟩ := Catalan.catalans_conjecture r j c b (by omega) (by omega) hc hb hd
  omega

theorem all_bases_nonunit {a b c i j r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hi : 3 ≤ i) (hj : 3 ≤ j) (hr : 3 ≤ r)
    (h : a^i + b^j = c^r) : 1 < a ∧ 1 < b ∧ 1 < c := by
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact no_unit_input (j:=j) hb hc (by omega) hr (by simpa using h)
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact no_unit_input (j:=i) ha hc (by omega) hr (by simpa [add_comm] using h)
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [one_pow] at h
    have ha0 := Nat.pow_pos (n := i) ha
    have hb0 := Nat.pow_pos (n := j) hb
    omega
  omega

end BealLayers
