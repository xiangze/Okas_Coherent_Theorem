import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

open TopologicalSpace TopCat

-- Complex n-space as a topological space
noncomputable def Cⁿ (n : ℕ) : TopCat := TopCat.of (Fin n → ℂ)

-- The presheaf of holomorphic functions on ℂⁿ
-- (using MDifferentiable from Mathlib.Geometry.Manifold.MFDeriv)
noncomputable def holomorphicPresheaf (n : ℕ) :
    TopCat.Presheaf CommRingCat (Cⁿ n) where
  obj U := CommRingCat.of {f : (Opposite.unop U) → ℂ //
              MDifferentiable (𝓘(ℂ, Fin n → ℂ)) (𝓘(ℂ, ℂ)) f}
  map := sorry  -- restriction maps, straightforward
  -- The sheaf condition holds since holomorphicity is a local property


-- What we want to prove eventually:
theorem oka_coherence (n : ℕ) :
    -- The sheaf of holomorphic functions on ℂⁿ, viewed as a
    -- module over itself, is coherent (= IsFinitePresentation
    -- for all its ideal subsheaves)
    ∀ (U : Opens (Cⁿ n))
      (m : ℕ)
      (φ : (holomorphicSheaf n).val.obj (op U) →ₗ[_]
            (holomorphicSheaf n).val.obj (op U)),
      -- the kernel sheaf is locally finitely generated
      sorry := sorry

-- The ring of convergent power series in n variables
-- (this type doesn't currently exist in Mathlib)
noncomputable def ConvergentPowerSeries (n : ℕ) : Type :=
  -- germs of holomorphic functions at 0 ∈ ℂⁿ
  -- = stalk of holomorphicPresheaf at 0
  (holomorphicPresheaf n).stalk 0

-- WPT statement (sketch):
theorem weierstrass_preparation
    (n : ℕ)
    (f : ConvergentPowerSeries (n + 1))
    -- f is "regular in zₙ of order d": f(0,...,0,zₙ) has a zero of order d
    (hf : IsRegularInLastVar f d) :
    ∃! (P : WeierstrrassPolynomial (ConvergentPowerSeries n) d)
       (u : ConvergentPowerSeries (n + 1))
       (hu : IsUnit u),
       f = u * P.toConvergentPowerSeries := sorry

-- Key algebraic lemma: if A is Noetherian and
-- A[[z]] (formal) is Noetherian, and we can divide,
-- then convergent power series over A is Noetherian.
-- (This uses WPT to reduce to the polynomial case.)

theorem convergentPowerSeries_isNoetherian :
    ∀ n : ℕ, IsNoetherianRing (ConvergentPowerSeries n) := by
  intro n
  induction n with
  | zero =>
    -- ConvergentPowerSeries 0 ≅ ℂ, which is a field
    exact inferInstance
  | succ n ih =>
    -- ConvergentPowerSeries (n+1) is Noetherian because:
    -- 1. ConvergentPowerSeries n is Noetherian (ih)
    -- 2. WPT gives a division algorithm reducing
    --    to ConvergentPowerSeries n [zₙ] (Noetherian by Hilbert basis)
    exact weierstrass_implies_noetherian ih weierstrass_preparation

-- If the stalk 𝒪_X,x is Noetherian for all x, and
-- every finitely-generated ideal sheaf subsheaf is locally finitely generated,
-- then 𝒪_X is coherent.

theorem coherent_of_locally_noetherian
    {X : TopCat} (𝒪 : Sheaf CommRingCat X)
    (h : ∀ x, IsNoetherianRing (𝒪.presheaf.stalk x)) :
    -- 𝒪 is coherent as a module over itself
    SheafOfModules.IsFinitePresentation
      (SheafOfModules.ofSheafOfRings 𝒪) := by
  -- Locally, sections are Noetherian, so every
  -- finitely generated submodule is finitely presented.
  -- Use IsQuasicoherent.of_coversTop to reduce to stalks.
  apply SheafOfModules.IsQuasicoherent.of_coversTop
  sorry
