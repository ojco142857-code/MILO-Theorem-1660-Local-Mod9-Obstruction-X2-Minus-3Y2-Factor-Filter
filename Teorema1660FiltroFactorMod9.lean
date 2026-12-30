import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith

namespace MILO.Cociente8181

/-!
# Teorema #1660 de MILO (`filtro_factor`)

Extracto autocontenido del Teorema `#1660` del Índice Maestro de MILO, procedente de
`FORMAL_N3/Cociente_8_181.lean` (Sección 8.181, líneas 61–86).

Demuestra la obstrucción local módulo `9` para la forma `x^2 - 3 * y^2` bajo `¬ (3 ∣ x^2 + y^2)`
y su transferencia a cualquier factorización `a * b = f * L * (x^2 - 3 * y^2)` con
`IsCoprime 9 (f * L)` y `9 ∣ a`.
-/

theorem tres (x : ℤ) (h : (3 : ℤ) ∣ x ^ 2) : (3 : ℤ) ∣ x := by
  have t : x ^ 2 % 3 = 0 := Int.emod_eq_zero_of_dvd h
  rw [sq, Int.mul_emod] at t
  have a : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases a with e | e | e
  · exact Int.dvd_of_emod_eq_zero e
  · rw [e] at t; omega
  · rw [e] at t; omega

theorem sin_nueve (x y : ℤ) (h : ¬ ((3 : ℤ) ∣ x ^ 2 + y ^ 2)) :
    ¬ (9 : ℤ) ∣ x ^ 2 - 3 * y ^ 2 := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := tres x ⟨3 * a + y ^ 2, by linarith⟩
  rw [hb] at ha
  have hy := tres y ⟨b ^ 2 - a, by linarith⟩
  apply h
  rw [sq, sq]
  exact dvd_add (dvd_mul_of_dvd_left (show (3 : ℤ) ∣ x from ⟨b, hb⟩) x)
    (dvd_mul_of_dvd_left hy y)

/-- **Teorema #1660 de MILO (`filtro_factor`)**:
    Si `9 ∣ a`, `a * b = f * L * (x^2 - 3 * y^2)`, `IsCoprime 9 (f * L)` y
    `¬ (3 ∣ x^2 + y^2)`, entonces `False`. -/
theorem filtro_factor (a b L f x y : ℤ) (ha : (9 : ℤ) ∣ a)
    (he : a * b = f * L * (x ^ 2 - 3 * y ^ 2)) (hu : IsCoprime (9 : ℤ) (f * L))
    (h : ¬ ((3 : ℤ) ∣ x ^ 2 + y ^ 2)) : False := by
  apply sin_nueve x y h
  apply hu.dvd_of_dvd_mul_left
  rw [← he]
  exact dvd_mul_of_dvd_left ha b

#print axioms filtro_factor

end MILO.Cociente8181
