# Teorema #1660 de MILO — Obstrucción local módulo $9$ para $x^2 - 3 y^2$ y filtro de factorización en $c = 2$

## Español

### Descripción científica

Este repositorio autocontenido certifica en **Lean 4.36.0 + Mathlib** y **SymPy** el **Teorema #1660** del Índice Maestro del proyecto **MILO** (`MILO.Cociente8181.filtro_factor`, Sección 8.181, extraído de `FORMAL_N3/Cociente_8_181.lean`, líneas 61–86).

Dentro de la investigación de cuadrados mágicos $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, distintos y primitivos con las ocho sumas mágicas iguales) en el **Nivel 3** ($N_3$, $\omega(E) = 3$), la Sección 8.181 analiza las evaluaciones en $\pm F n$ y las valuaciones del cociente $k$ ($a b = G k$) en la orientación mixta de $c = 2$. El Teorema `#1660` certifica el filtro de obstrucción módulo $9$: si $9 \mid a$, $a b = f L (x^2 - 3 y^2)$, $\mathrm{IsCoprime}(9, f L)$ y $3 \nmid (x^2 + y^2)$, se obtiene una contradicción (`False`), lo que excluye $9 \mid k$ en el eje mixto.

### Enunciado formal y extensión estructural

- **Teorema `#1660` (`filtro_factor`):** si $9 \mid a$, $a b = f L (x^2 - 3 y^2)$, $\mathrm{IsCoprime}(9, f L)$ y $3 \nmid (x^2 + y^2)$, entonces `False`.
- **Motor 1 (`motor_1_equivalencia_exacta_mod9`):** caracterización exacta $9 \mid (x^2 - 3 y^2) \iff (3 \mid x \land 3 \mid y)$ y fortalecimiento $9 \mid (x^2 - 3 y^2) \Rightarrow 9 \mid (x^2 + y^2)$.
- **Motor 2 (`motor_2_puente_dicotomia_ab_eje_mixto`):** puente completo de la Sección 8.181 sobre las dos identidades simultáneas del par $(a, b)$, descartando $9 \mid a \lor 9 \mid b$.
- **Motor 3 (`motor_3_residuos_exactos_mod9`):** clasificación completa de los $81$ pares módulo $9$: bajo $3 \nmid (x^2 + y^2)$, el residuo $(x^2 - 3 y^2) \bmod 9$ pertenece exclusivamente a $\{1, 4, 6, 7\}$ (nunca $0$).
- **Motor 4 (`motor_4_necesidad_hipotesis_y_testigos_exactos`):** contraejemplos exactos demostrando la necesidad estricta de $3 \nmid (x^2 + y^2)$, de $\mathrm{IsCoprime}(9, f L)$ y de $9 \mid a$ frente a $3 \mid a$.

### Delimitación honesta del alcance

Este resultado certifica la obstrucción local módulo $9$ para $x^2 - 3 y^2$ y su transferencia al filtro $9 \nmid k$ en la orientación mixta de $c = 2$ (Sección 8.181). No cierra por sí solo las subfamilias abiertas A/B/C donde las desigualdades estrictas sobreviven, ni el Nivel 3 global ($N_3$), ni el problema general $9/9$ con $\omega(E) \ge 4$.

### Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_1660.pdf` / `Articulo_Cientifico_Teorema_1660.tex`
2. `Demostracion_Completa_Teorema_1660.pdf` / `Demostracion_Completa_Teorema_1660.tex`
3. `Teorema1660FiltroFactorMod9.lean` (extracto puro autocontenido del Teorema `#1660`)
4. `Teorema1660FiltroFactorMod9Verificado.lean` (Motores 1–4 y `teorema_maestro_1660`)
5. `README.md`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` (`leanprover/lean4:v4.36.0`)

---

## English

### Scientific Description

This self-contained repository formally certifies in **Lean 4.36.0 + Mathlib** and **SymPy** **Theorem #1660** of the **MILO** Master Index (`MILO.Cociente8181.filtro_factor`, Section 8.181, extracted from `FORMAL_N3/Cociente_8_181.lean`, lines 61–86).

Within the study of strictly positive $3 \times 3$ magic squares of nine distinct primitive integer squares ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums) at **Level 3** ($N_3$, $\omega(E) = 3$), Section 8.181 analyzes evaluations at $\pm F n$ and valuations of the quotient $k$ ($a b = G k$) in the mixed $c = 2$ orientation. Theorem `#1660` certifies the modulo-$9$ factor obstruction: if $9 \mid a$, $a b = f L (x^2 - 3 y^2)$, $\mathrm{IsCoprime}(9, f L)$ and $3 \nmid (x^2 + y^2)$, then `False`.

### Structural Extensions

- **Engine 1 (`motor_1_equivalencia_exacta_mod9`):** exact equivalence $9 \mid (x^2 - 3 y^2) \iff (3 \mid x \land 3 \mid y)$ and strengthening $9 \mid (x^2 - 3 y^2) \Rightarrow 9 \mid (x^2 + y^2)$.
- **Engine 2 (`motor_2_puente_dicotomia_ab_eje_mixto`):** full Section 8.181 bridge ruling out $9 \mid a \lor 9 \mid b$ from the paired identities.
- **Engine 3 (`motor_3_residuos_exactos_mod9`):** exhaustive classification of all $81$ pairs mod $9$: whenever $3 \nmid (x^2 + y^2)$, $(x^2 - 3 y^2) \bmod 9 \in \{1, 4, 6, 7\}$.
- **Engine 4 (`motor_4_necesidad_hipotesis_y_testigos_exactos`):** exact witnesses proving strict necessity of each hypothesis.

### Honest Scope Delimitation

This theorem certifies the modulo-$9$ obstruction for $x^2 - 3 y^2$ and its transfer to the quotient filter $9 \nmid k$ in Section 8.181. It does not by itself close the open A/B/C subfamilies, global Level 3 ($N_3$), or the general $9/9$ problem for $\omega(E) \ge 4$.

### Author

- **Guillermo Antonio Rojas Avilés** — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)
