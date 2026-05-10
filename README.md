# Toward the proof of Oka's coherent theorem

## statement
[The sheaf of holomorphic functions over a complex manifold is coherent ](https://en.wikipedia.org/wiki/Oka_coherence_theorem)

## skeleton of the proof
1. Power series rings in n variables (ℂ{z₁,...,zₙ})
2. Weierstrass Division Theorem
3. Weierstrass Preparation Theorem (WPT)
4. 𝒪ₙ is Noetherian (by induction on n using WPT)
5. 𝒪ₙ is a UFD (consequence of 3,4)
6. Coherence of 𝒪_X via local Noetherianity

```
ℂ is a field (Mathlib ✓)
    ↓
ConvergentPowerSeries 0 ≅ ℂ is Noetherian (trivial)
    ↓ (Weierstrass Division + Hilbert basis, by induction)
ConvergentPowerSeries n is Noetherian  [MISSING: WPT]
    ↓ (stalkwise)
𝒪_{ℂⁿ,x} is Noetherian for all x  [MISSING: stalk ≅ germ]
    ↓ (coherent_of_locally_noetherian)
𝒪_{ℂⁿ} is coherent  [MISSING: definition + IsFinitePresentation]
    ↓ (local model, charts)
𝒪_M is coherent for any complex manifold M  [MISSING: manifold generalization]
```
## proof code
[proof code with sorrys](Coherent/Oka_skeleton.lean)

### Current status of Mathlib

|Component |Mathlib status|
|---|---|
|Complex manifolds|✅ Mathlib.Geometry.Manifold.Complex|
|Holomorphic sheaf definition|🚧 not built as a sheaf object|
|SheafOfModules, IsQuasicoherent|✅ algebraic setting|
|Weierstrass Preparation Theorem|❌ not formalized|
|Noetherianity of 𝒪ₙ|❌ not formalized|
|Oka's coherence theorem|❌ not formalized|

## definition of (Quasi) Coherent Sheaves 
- Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent — for quasi-coherent and finitely-presented sheaves
- Mathlib.AlgebraicGeometry.Modules.* — for sheaves of modules on schemes

in Mathlib

| Concept | Mathlib4 status | Key identifier |
|---|---|---|
| Sheaves of modules | ✅ | `SheafOfModules` |
| Quasi-coherent | ✅ | `SheafOfModules.IsQuasicoherent` |
| Finite presentation | ✅ | `SheafOfModules.IsFinitePresentation` |
| Coherent (Noetherian) | 🚧 partial | use `IsFinitePresentation` |
| Coherent topology | ✅ | `coherentTopology` |
| Derived category | ✅ | `DerivedCategory` |
| Sheaf cohomology | 🚧 partial | `CategoryTheory.Abelian.Ext` |

## definition of Shelf of Holomorphic functions
[proof code](Coherent/HolomorphicShelf.lean)

## [Weirstrass's preparation theorem (WPT)](https://math.libretexts.org/Bookshelves/Analysis/Tasty_Bits_of_Several_Complex_Variables_(Lebl)/06%3A_Complex_Analytic_Varieties/6.02%3A_Weierstrass_Preparation_and_Division_Theorems)

[sketch](WPT_Lean4.md)

[proof code](Coherent/WPT_complete.lean)

remained sorry

|Gap|Why it stays sorry|Closest Mathlib pathh|
|---|---|---|
|coeff_zero — elementary symmetric functions vanish at z'=0|Needs tracking Newton's identity recurrence explicitly|Pure algebra over ℂ; no missing theorem|
|Polynomial identity principle in uniqueness|Needs AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq applied to a polynomial|The theorem exists; connecting it to P.eval needs 5 lines|
|hu_nonvan — unit is nonzero|Needs analyticOrderAt_mul to match orders of f and P|The theorem exists in Mathlib.Analysis.Analytic.Order|

## Noetherianity of 𝒪ₙ
