import Teorema1660FiltroFactorMod9

namespace MILO.Cociente8181.Verificado1660

open MILO.Cociente8181

/-!
# Verificación estructural y motores del Teorema #1660 de MILO

Este módulo extiende `Teorema1660FiltroFactorMod9.lean` con cuatro motores estructurales
certificados en Lean 4.36.0 + Mathlib:

1. **Motor 1 (`motor_1_equivalencia_exacta_mod9`):** Caracterización exacta en `ℤ`:
   `9 ∣ (x^2 - 3 * y^2) ↔ (3 ∣ x ∧ 3 ∣ y)`, y corolario fuerte `9 ∣ (x^2 - 3 * y^2) → 9 ∣ (x^2 + y^2)`.
2. **Motor 2 (`motor_2_puente_dicotomia_ab_eje_mixto`):** Puente completo de la Sección 8.181:
   bajo las dos identidades simultáneas del par `(a, b)`, si `9 ∣ a ∨ 9 ∣ b` con coprimalidad
   `IsCoprime 9 (f1 * E1)` y `IsCoprime 9 (f2 * E2)` y `¬ (3 ∣ u^2 + v^2)`, `¬ (3 ∣ x^2 + y^2)`,
   entonces `False`.
3. **Motor 3 (`motor_3_residuos_exactos_mod9`):** Clasificación completa de `(x^2 - 3 * y^2) % 9`
   cuando `¬ (3 ∣ x^2 + y^2)`: el residuo pertenece exclusivamente a `{1, 4, 6, 7}` (en particular
   nunca es `0`, y `v_3(x^2 - 3 * y^2) ∈ {0, 1}`).
4. **Motor 4 (`motor_4_necesidad_hipotesis_y_testigos_exactos`):** Contraejemplos exactos que
   prueban la necesidad estricta de `¬ (3 ∣ x^2 + y^2)` (`(3, 3)`), de `IsCoprime 9 (f * L)`
   (`f = 9`, `(1, 1)`), y de `9 ∣ a` frente a solo `3 ∣ a` (`a = 3`, `(3, 1)`).
-/

/-- **Motor 1 (Equivalencia exacta módulo 9 y fortalecimiento a `9 ∣ x^2 + y^2`):**
    Para cualesquiera `x, y : ℤ`, `9 ∣ x^2 - 3 * y^2 ↔ (3 ∣ x ∧ 3 ∣ y)`, y en consecuencia
    `9 ∣ x^2 - 3 * y^2 → 9 ∣ x^2 + y^2`. -/
theorem motor_1_equivalencia_exacta_mod9 (x y : ℤ) :
    ((9 : ℤ) ∣ x ^ 2 - 3 * y ^ 2 ↔ ((3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y)) ∧
    ((9 : ℤ) ∣ x ^ 2 - 3 * y ^ 2 → (9 : ℤ) ∣ x ^ 2 + y ^ 2) := by
  have hiff : (9 : ℤ) ∣ x ^ 2 - 3 * y ^ 2 ↔ ((3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y) := by
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := tres x ⟨3 * a + y ^ 2, by linarith⟩
      rw [hb] at ha
      have hy := tres y ⟨b ^ 2 - a, by linarith⟩
      exact ⟨⟨b, hb⟩, hy⟩
    · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
      refine ⟨b ^ 2 - 3 * c ^ 2, ?_⟩
      rw [hb, hc]; ring
  refine ⟨hiff, ?_⟩
  intro h9
  rcases hiff.mp h9 with ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
  refine ⟨b ^ 2 + c ^ 2, ?_⟩
  rw [hb, hc]; ring

/-- **Motor 2 (Puente de dicotomía sobre el par `(a, b)` de la Sección 8.181):**
    Si `a * c1 = f1 * E1 * (u^2 - 3 * v^2)` y `b * c2 = f2 * E2 * (x^2 - 3 * y^2)`, con
    `IsCoprime 9 (f1 * E1)`, `IsCoprime 9 (f2 * E2)`, `¬ (3 ∣ u^2 + v^2)` y `¬ (3 ∣ x^2 + y^2)`,
    entonces `9 ∣ a ∨ 9 ∣ b` es imposible. -/
theorem motor_2_puente_dicotomia_ab_eje_mixto
    (a b c1 c2 f1 E1 f2 E2 u v x y : ℤ)
    (he1 : a * c1 = f1 * E1 * (u ^ 2 - 3 * v ^ 2))
    (he2 : b * c2 = f2 * E2 * (x ^ 2 - 3 * y ^ 2))
    (hu1 : IsCoprime (9 : ℤ) (f1 * E1))
    (hu2 : IsCoprime (9 : ℤ) (f2 * E2))
    (huv : ¬ ((3 : ℤ) ∣ u ^ 2 + v ^ 2))
    (hxy : ¬ ((3 : ℤ) ∣ x ^ 2 + y ^ 2))
    (h9 : (9 : ℤ) ∣ a ∨ (9 : ℤ) ∣ b) : False := by
  rcases h9 with ha | hb
  · exact filtro_factor a c1 E1 f1 u v ha he1 hu1 huv
  · exact filtro_factor b c2 E2 f2 x y hb he2 hu2 hxy

/-- **Motor 3 (Clasificación exacta de residuos módulo 9):**
    Si `¬ (3 ∣ x^2 + y^2)`, entonces `(x^2 - 3 * y^2) % 9 ∈ {1, 4, 6, 7}`.
    En particular nunca es `0 mod 9`. -/
theorem motor_3_residuos_exactos_mod9 (x y : ℤ)
    (h : ¬ ((3 : ℤ) ∣ x ^ 2 + y ^ 2)) :
    (x ^ 2 - 3 * y ^ 2) % 9 = 1 ∨
    (x ^ 2 - 3 * y ^ 2) % 9 = 4 ∨
    (x ^ 2 - 3 * y ^ 2) % 9 = 6 ∨
    (x ^ 2 - 3 * y ^ 2) % 9 = 7 := by
  let qx := x / 9
  let rx := x % 9
  let qy := y / 9
  let ry := y % 9
  have hx : x = 9 * qx + rx := by omega
  have hy : y = 9 * qy + ry := by omega
  have hEq : x ^ 2 - 3 * y ^ 2 =
      (rx ^ 2 - 3 * ry ^ 2) +
      9 * (9 * qx ^ 2 + 2 * qx * rx - 27 * qy ^ 2 - 6 * qy * ry) := by
    rw [hx, hy]; ring
  have hmod : (x ^ 2 - 3 * y ^ 2) % 9 = (rx ^ 2 - 3 * ry ^ 2) % 9 := by
    rw [hEq, Int.add_mul_emod_self_left]
  have hnot3 : ¬ (rx % 3 = 0 ∧ ry % 3 = 0) := by
    rintro ⟨hx0, hy0⟩
    apply h
    have hx3 : x % 3 = 0 := by omega
    have hy3 : y % 3 = 0 := by omega
    obtain ⟨bx, hbx⟩ := Int.dvd_of_emod_eq_zero hx3
    obtain ⟨by_, hby⟩ := Int.dvd_of_emod_eq_zero hy3
    refine ⟨3 * bx ^ 2 + 3 * by_ ^ 2, ?_⟩
    rw [hbx, hby]; ring
  rw [hmod]
  have hx_cases : rx = 0 ∨ rx = 1 ∨ rx = 2 ∨ rx = 3 ∨ rx = 4 ∨
                  rx = 5 ∨ rx = 6 ∨ rx = 7 ∨ rx = 8 := by omega
  have hy_cases : ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 ∨ ry = 4 ∨
                  ry = 5 ∨ ry = 6 ∨ ry = 7 ∨ ry = 8 := by omega
  rcases hx_cases with hrx | hrx | hrx | hrx | hrx | hrx | hrx | hrx | hrx <;>
    rcases hy_cases with hry | hry | hry | hry | hry | hry | hry | hry | hry <;>
    rw [hrx, hry] at hnot3 ⊢ <;> omega

/-- **Motor 4 (Necesidad estricta de las tres hipótesis con testigos exactos):**
    1. Sin `¬ (3 ∣ x^2 + y^2)`: `(x, y) = (3, 3)` cumple `9 ∣ 9`, `9 * (-2) = 1 * 1 * (3^2 - 3 * 3^2)` y `IsCoprime 9 (1 * 1)`.
    2. Sin `IsCoprime 9 (f * L)`: `(x, y) = (1, 1)` cumple `¬ (3 ∣ 1^2 + 1^2)`, `9 ∣ 9`, `9 * (-2) = 9 * 1 * (1^2 - 3 * 1^2)`.
    3. Sin `9 ∣ a` (solo `3 ∣ a`): `(x, y) = (3, 1)` cumple `¬ (3 ∣ 3^2 + 1^2)`, `3 ∣ 3`, `3 * 2 = 1 * 1 * (3^2 - 3 * 1^2)` y `IsCoprime 9 (1 * 1)`. -/
theorem motor_4_necesidad_hipotesis_y_testigos_exactos :
    ((9 : ℤ) ∣ 9 ∧ (9 : ℤ) * (-2) = 1 * 1 * (3 ^ 2 - 3 * 3 ^ 2) ∧ IsCoprime (9 : ℤ) (1 * 1)) ∧
    ((9 : ℤ) ∣ 9 ∧ (9 : ℤ) * (-2) = 9 * 1 * (1 ^ 2 - 3 * 1 ^ 2) ∧ ¬ ((3 : ℤ) ∣ 1 ^ 2 + 1 ^ 2)) ∧
    ((3 : ℤ) ∣ 3 ∧ (3 : ℤ) * 2 = 1 * 1 * (3 ^ 2 - 3 * 1 ^ 2) ∧ IsCoprime (9 : ℤ) (1 * 1) ∧
      ¬ ((3 : ℤ) ∣ 3 ^ 2 + 1 ^ 2)) := by
  refine ⟨⟨⟨1, by omega⟩, by omega, ⟨0, 1, by ring⟩⟩,
          ⟨⟨1, by omega⟩, by omega, ?_⟩,
          ⟨⟨1, by omega⟩, by omega, ⟨0, 1, by ring⟩, ?_⟩⟩
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨k, hk⟩; omega

/-- **Teorema Maestro del Paquete #153 (Teorema #1660 de MILO):**
    Integra `filtro_factor` con los cuatro motores estructurales de equivalencia exacta módulo 9,
    puente de dicotomía en `(a, b)`, clasificación de residuos `{1, 4, 6, 7}` y necesidad de hipótesis. -/
theorem teorema_maestro_1660 :
    (∀ a b L f x y : ℤ, (9 : ℤ) ∣ a → a * b = f * L * (x ^ 2 - 3 * y ^ 2) →
      IsCoprime (9 : ℤ) (f * L) → ¬ ((3 : ℤ) ∣ x ^ 2 + y ^ 2) → False) ∧
    (∀ x y : ℤ, ((9 : ℤ) ∣ x ^ 2 - 3 * y ^ 2 ↔ ((3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y)) ∧
      ((9 : ℤ) ∣ x ^ 2 - 3 * y ^ 2 → (9 : ℤ) ∣ x ^ 2 + y ^ 2)) ∧
    (∀ a b c1 c2 f1 E1 f2 E2 u v x y : ℤ,
      a * c1 = f1 * E1 * (u ^ 2 - 3 * v ^ 2) → b * c2 = f2 * E2 * (x ^ 2 - 3 * y ^ 2) →
      IsCoprime (9 : ℤ) (f1 * E1) → IsCoprime (9 : ℤ) (f2 * E2) →
      ¬ ((3 : ℤ) ∣ u ^ 2 + v ^ 2) → ¬ ((3 : ℤ) ∣ x ^ 2 + y ^ 2) →
      ((9 : ℤ) ∣ a ∨ (9 : ℤ) ∣ b) → False) ∧
    (∀ x y : ℤ, ¬ ((3 : ℤ) ∣ x ^ 2 + y ^ 2) →
      (x ^ 2 - 3 * y ^ 2) % 9 = 1 ∨ (x ^ 2 - 3 * y ^ 2) % 9 = 4 ∨
      (x ^ 2 - 3 * y ^ 2) % 9 = 6 ∨ (x ^ 2 - 3 * y ^ 2) % 9 = 7) ∧
    (((9 : ℤ) ∣ 9 ∧ (9 : ℤ) * (-2) = 1 * 1 * (3 ^ 2 - 3 * 3 ^ 2) ∧ IsCoprime (9 : ℤ) (1 * 1)) ∧
     ((9 : ℤ) ∣ 9 ∧ (9 : ℤ) * (-2) = 9 * 1 * (1 ^ 2 - 3 * 1 ^ 2) ∧ ¬ ((3 : ℤ) ∣ 1 ^ 2 + 1 ^ 2)) ∧
     ((3 : ℤ) ∣ 3 ∧ (3 : ℤ) * 2 = 1 * 1 * (3 ^ 2 - 3 * 1 ^ 2) ∧ IsCoprime (9 : ℤ) (1 * 1) ∧
       ¬ ((3 : ℤ) ∣ 3 ^ 2 + 1 ^ 2))) := by
  exact ⟨filtro_factor,
         motor_1_equivalencia_exacta_mod9,
         motor_2_puente_dicotomia_ab_eje_mixto,
         motor_3_residuos_exactos_mod9,
         motor_4_necesidad_hipotesis_y_testigos_exactos⟩

#print axioms motor_1_equivalencia_exacta_mod9
#print axioms motor_2_puente_dicotomia_ab_eje_mixto
#print axioms motor_3_residuos_exactos_mod9
#print axioms motor_4_necesidad_hipotesis_y_testigos_exactos
#print axioms teorema_maestro_1660

end MILO.Cociente8181.Verificado1660
