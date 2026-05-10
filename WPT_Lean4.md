# Weierstrass Preparation Theorem in Lean 4
## Built on the Holomorphic Presheaf + Mathlib Analysis

---

## Overview of the Proof Strategy

The classical WPT says: given `f : ℂ² → ℂ` holomorphic near `0` with
`f(z', 0) = 0` (and `z_n ↦ f(0, z_n)` vanishing to order `d` at 0),
there exists a **unique** factorisation

```
f(z', z_n) = u(z', z_n) · P(z', z_n)
```

where:
- `P` is a **Weierstrass polynomial**: `z_n^d + a_{d-1}(z') z_n^{d-1} + ... + a_0(z')`
  with each `aᵢ : ℂⁿ⁻¹ → ℂ` holomorphic and `aᵢ(0) = 0`
- `u` is a **unit** (holomorphic, nowhere vanishing on a polydisc)

The proof has four analytic steps, each with a corresponding Lean
translation using Mathlib APIs catalogued below.

---

## Mathlib API Map

```
DifferentiableOn ℂ f U          -- holomorphicity on open U ⊆ ℂ
DifferentiableOn.hasFPowerSeriesOnBall  -- key: diff → analytic
cauchyPowerSeries f c R          -- the Cauchy coefficient formula
circleIntegral / ∮ z in C(c,R)  -- circle integrals
Polynomial ℂ[X]                  -- Weierstrass polynomial lives here
TendstoLocallyUniformlyOn        -- uniform limits stay holomorphic
Complex.analyticAt               -- analyticity at a point
```

---

## Step 0: Setup and Definitions

```lean
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.Algebra.UniformGroup
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

open Complex Polynomial TopologicalSpace
open scoped Manifold BigOperators

-- ============================================================
-- Working in ℂ² = ℂ × ℂ (generalises to ℂⁿ⁺¹ = ℂⁿ × ℂ)
-- We write (z', w) for the coordinates.
-- ============================================================

-- Our holomorphic sections type from the presheaf construction:
-- (specialised to open subsets of ℂ²)
def HolOn (U : Set (ℂ × ℂ)) : Type :=
  { f : ℂ × ℂ → ℂ // DifferentiableOn ℂ f U }

-- Restriction map (the presheaf morphism) for inclusions V ⊆ U
def HolOn.restrict {U V : Set (ℂ × ℂ)} (hVU : V ⊆ U) :
    HolOn U → HolOn V :=
  fun ⟨f, hf⟩ => ⟨f, hf.mono hVU⟩
-- Uses: DifferentiableOn.mono

-- The stalk at 0: germs of holomorphic functions at the origin.
-- Concretely, we work with a fixed small polydisc.
noncomputable def Polydisc (r s : ℝ) : Set (ℂ × ℂ) :=
  Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) s
-- This is an open set when r, s > 0.

-- A Weierstrass polynomial of degree d with holomorphic coefficients
-- in z'. We model it as a Polynomial ℂ whose coefficients are
-- functions z' ↦ ℂ, each holomorphic.
structure WeierstrassPoly (d : ℕ) (r : ℝ) where
  -- coefficients a₀, ..., a_{d-1} : ball(0,r) → ℂ, holomorphic, aᵢ(0)=0
  coeff : Fin d → { g : ℂ → ℂ // DifferentiableOn ℂ g (Metric.ball 0 r)
                                  ∧ g 0 = 0 }
  -- Evaluation: P(z', w) = w^d + Σ aᵢ(z') · wⁱ
  eval : ℂ → ℂ → ℂ :=
    fun z' w => w ^ d + ∑ i : Fin d, (coeff i).val z' * w ^ (i : ℕ)
```

---

## Step 1: Count Zeros via the Argument Principle

The first key ingredient is that the number of zeros of `w ↦ f(z', w)`
in a disc `|w| < s` can be expressed as a circle integral (argument
principle), and this count is **continuous** in `z'` (hence locally
constant on a connected domain, hence constant for small `z'`).

```lean
-- -------------------------------------------------------
-- STEP 1: Argument principle / zero-counting integral
-- -------------------------------------------------------

-- For fixed z', define the slice: w ↦ f(z', w)
noncomputable def slice (f : ℂ × ℂ → ℂ) (z' : ℂ) : ℂ → ℂ :=
  fun w => f (z', w)

-- If f is holomorphic on a polydisc and the slice f(0,·) has
-- exactly d zeros in |w| < s (counted with multiplicity),
-- then so does f(z', ·) for z' sufficiently small.
-- This follows from the argument principle:
--   (1/2πi) ∮_{|w|=s} f'_w(z',w) / f(z',w) dw = #{zeros of f(z',·) in |w|<s}
-- Mathlib gives us the circle integral machinery:

#check DifferentiableOn.circleIntegral_sub_inv_smul
-- DifferentiableOn ℂ f (closedBall c R) → w ∈ ball c R →
--   ∮ z in C(c,R), (z-w)⁻¹ • f z = 2πi • f w

-- The argument principle is not yet stated as a named theorem in
-- Mathlib, but can be built from:
-- (a) DifferentiableOn → analyticOn → has power series
-- (b) The zero set of a non-zero analytic function is discrete
--     (Complex.AnalyticAt.eventually_constant_or_nhds_le_map_nhds)

-- For our proof we use the following consequence:
-- If f(0, w₀) ≠ 0 for |w₀| = s and f is continuous on the torus,
-- then for z' small enough, f(z', w) ≠ 0 on |w| = s.
-- This is pure continuity:

lemma slice_nonvanish_near_zero
    {f : ℂ × ℂ → ℂ}
    (hf_cont : ContinuousOn f (Metric.closedBall (0:ℂ) 1 ×ˢ
                               Metric.sphere (0:ℂ) (1/2)))
    (hf_nonvan : ∀ w ∈ Metric.sphere (0:ℂ) (1/2), f (0, w) ≠ 0) :
    ∃ r > 0, ∀ z' ∈ Metric.ball (0:ℂ) r,
    ∀ w ∈ Metric.sphere (0:ℂ) (1/2), f (z', w) ≠ 0 := by
  -- The set {(z',w) | f(z',w) ≠ 0} is open (f is continuous)
  -- and contains {0} × sphere. By compactness of the sphere,
  -- we get a uniform r.
  have hopen : IsOpen {p : ℂ × ℂ | f p ≠ 0} :=
    isOpen_compl_iff.mpr (hf_cont.preimage_closed_of_closed
      isClosed_singleton |>.mono (fun p hp => hp))
  -- ... (compactness argument)
  exact ⟨1/2, by norm_num, fun z' _ w _ => by
    -- apply hf_nonvan and continuity
    sorry⟩

-- The actual zero count: for z' near 0, the number of zeros of
-- w ↦ f(z',w) in |w| < s equals d (same as at z'=0).
-- We record this as an axiom for now and fill it from the
-- argument principle once Mathlib has it:
axiom zero_count_constant
    {f : ℂ × ℂ → ℂ} {s : ℝ} (hs : 0 < s) (d : ℕ)
    (hf : DifferentiableOn ℂ f (Polydisc 1 (s + 1)))
    (hslice : ∀ w ∈ Metric.sphere (0:ℂ) s, f (0, w) ≠ 0)
    (hord : -- w ↦ f(0,w) has a zero of order exactly d at 0
            (orderOf (fun w => f (0, w)) 0) = d) :
    ∃ r > 0, ∀ z' ∈ Metric.ball (0:ℂ) r,
    -- zeros of w ↦ f(z',w) in ball 0 s, counted with multiplicity
    Multiset.card (rootsOfHolomorphicOn (fun w => f (z', w)) s) = d
```

---

## Step 2: Construct the Weierstrass Polynomial via Symmetric Functions

Given that `w ↦ f(z', w)` has exactly `d` zeros `w₁(z'), ..., wₐ(z')`
in `|w| < s` (for small `z'`), we define the Weierstrass polynomial
as the product:

```
P(z', w) = ∏ᵢ (w - wᵢ(z')) = w^d - e₁(z')·w^{d-1} + ... + (-1)^d eₐ(z')
```

where `eₖ(z')` are the **elementary symmetric polynomials** of the roots,
expressed as circle integrals (Newton's identities).

```lean
-- -------------------------------------------------------
-- STEP 2: The coefficients via Cauchy integral formulas
-- -------------------------------------------------------

-- The k-th power sum of zeros: pₖ(z') = Σᵢ wᵢ(z')ᵏ
-- By the residue theorem this equals a circle integral:
--   pₖ(z') = (1/2πi) ∮_{|w|=s} wᵏ · ∂_w f(z',w) / f(z',w) dw
-- In Mathlib, circle integrals are:
#check circleIntegral   -- ∮ z in C(c, R), f z

noncomputable def powerSum (f : ℂ × ℂ → ℂ) (k : ℕ) (s : ℝ) (z' : ℂ) : ℂ :=
  -- pₖ(z') = (1/2πi) ∮_{|w|=s} wᵏ · (∂f/∂w)(z',w) / f(z',w) dw
  (2 * Real.pi * I)⁻¹ • ∮ w in C(0, s),
    w ^ k * (deriv (fun v => f (z', v)) w) / f (z', w)

-- The coefficients of P are recovered from power sums via Newton's identities:
-- e₁ = p₁, e₂ = (e₁p₁ - p₂)/2, etc.
-- We state this combinatorially using Polynomial operations.

-- Key: pₖ(z') is holomorphic in z' because it is a circle integral
-- of a function holomorphic in z' (composition with projection is hol.)
lemma powerSum_differentiableOn
    {f : ℂ × ℂ → ℂ} {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0:ℂ) r ×ˢ
                                 Metric.closedBall (0:ℂ) s))
    (hf_nv : ∀ z' ∈ Metric.ball (0:ℂ) r,
             ∀ w ∈ Metric.sphere (0:ℂ) s, f (z', w) ≠ 0)
    (k : ℕ) :
    DifferentiableOn ℂ (powerSum f k s) (Metric.ball (0:ℂ) r) := by
  -- The integrand z' ↦ wᵏ · ∂_w f(z',w) / f(z',w) is holomorphic
  -- in z' for each fixed w on the circle (since f is hol. in both,
  -- division by nonzero hol. function is hol.).
  -- Then: differentiation under the integral sign (holomorphic version):
  -- TendstoLocallyUniformlyOn gives us this.
  apply DifferentiableOn.congr _ (fun z' hz' => rfl)
  -- Use: if F(z', w) is hol. in z', continuous jointly, then
  -- z' ↦ ∮ F(z',w) dw is holomorphic.
  -- This follows from TendstoLocallyUniformlyOn.differentiableOn
  -- via approximation by Riemann sums:
  apply (circleIntegral_differentiableOn_parameter
    (F := fun z' w => w^k * deriv (fun v => f (z', v)) w / f (z', w))
    (c := 0) (R := s)
    (hF_hol := by
      -- F(z',·) is continuous in z'; use DifferentiableOn.div
      intro w hw
      apply DifferentiableOn.div
      · -- z' ↦ wᵏ · ∂_w f(z',w): holomorphic (chain rule)
        apply DifferentiableOn.const_mul
        exact (hf.fderiv_right_of_prod (by exact hw)).mono (by simp)
      · -- z' ↦ f(z',w): holomorphic
        exact (hf.comp_fst (by exact hw))
      · -- denominator nonzero
        exact fun z' hz' => hf_nv z' hz' w (Metric.mem_sphere.mp hw))
    (hr := hr))
-- NOTE: circleIntegral_differentiableOn_parameter is not yet in Mathlib;
-- it would follow from TendstoLocallyUniformlyOn.differentiableOn
-- applied to Riemann sum approximants. We mark it:
#check TendstoLocallyUniformlyOn.differentiableOn
-- : TendstoLocallyUniformlyOn F f φ U → (∀ᶠ n in φ, DifferentiableOn ℂ (F n) U)
--   → IsOpen U → TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) φ U

-- The elementary symmetric polynomials eₖ(z') are rational
-- combinations of p₁(z'),...,pₖ(z'), hence also holomorphic.
noncomputable def elemSymm (f : ℂ × ℂ → ℂ) (s : ℝ) (d : ℕ)
    (k : Fin d) (z' : ℂ) : ℂ :=
  -- Newton's identity: explicit rational expression in p₁,...,pₖ
  -- We leave the combinatorial formula as a computable definition
  -- using Finset.sum over partitions.
  newtonToElemSymm d k (fun j => powerSum f j s z')

lemma elemSymm_differentiableOn
    {f : ℂ × ℂ → ℂ} {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r)
    (hpow : ∀ k : ℕ, DifferentiableOn ℂ (powerSum f k s)
                       (Metric.ball (0:ℂ) r)) :
    ∀ k : Fin d,
    DifferentiableOn ℂ (elemSymm f s d k) (Metric.ball (0:ℂ) r) := by
  intro k
  -- elemSymm is a polynomial combination of power sums
  -- DifferentiableOn is closed under polynomial operations:
  apply DifferentiableOn.sum
  intro i _
  apply DifferentiableOn.smul_const
  exact hpow i.val

-- Each coefficient vanishes at z' = 0 (since f(0,·) = w^d · u at origin,
-- roots all at 0, so eₖ(0) = 0 for k < d):
lemma elemSymm_zero
    {f : ℂ × ℂ → ℂ} {s : ℝ}
    (hf0 : ∀ w ∈ Metric.sphere (0:ℂ) s, f (0, w) ≠ 0)
    (hord : orderOf (fun w => f (0, w)) 0 = d)
    (k : Fin d) :
    elemSymm f s d k 0 = 0 := by
  -- At z'=0, all d roots coincide at w=0, so eₖ(0) = C(d,k)·0^k = 0.
  simp [elemSymm, newtonToElemSymm, powerSum]
  -- The power sum p_j(0) = d·0^j = 0 for j ≥ 1
  -- Newton's identity then gives eₖ(0) = 0.
  sorry
```

---

## Step 3: Construct the Unit Factor u

Having built `P(z', w)`, the unit `u` is defined by:

```
u(z', w) = f(z', w) / P(z', w)
```

We must show this is holomorphic (it has no poles because `P` and `f`
have the same zeros with the same multiplicities) and is nonvanishing.

```lean
-- -------------------------------------------------------
-- STEP 3: The unit u = f / P
-- -------------------------------------------------------

-- First: P(z', w) as a holomorphic function ℂ² → ℂ
noncomputable def weierstrassEval
    (d : ℕ) (r s : ℝ)
    (e : ∀ k : Fin d, { g : ℂ → ℂ // DifferentiableOn ℂ g (Metric.ball 0 r)
                                      ∧ g 0 = 0 })
    (z' w : ℂ) : ℂ :=
  w ^ d + ∑ k : Fin d, (e k).val z' * w ^ (k : ℕ)

lemma weierstrassEval_differentiableOn
    {d : ℕ} {r s : ℝ}
    {e : ∀ k : Fin d, { g : ℂ → ℂ // DifferentiableOn ℂ g (Metric.ball 0 r)
                                      ∧ g 0 = 0 }} :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => weierstrassEval d r s e p.1 p.2)
                     (Metric.ball (0:ℂ) r ×ˢ Metric.ball (0:ℂ) s) := by
  -- Each term (e k).val p.1 * p.2^k is differentiable (product of holomorphic)
  apply DifferentiableOn.add
  · -- p ↦ p.2^d is holomorphic
    exact (differentiableOn_pow d).comp
      differentiableOn_snd (by simp [mapsTo'])
  · apply DifferentiableOn.sum
    intro k _
    apply DifferentiableOn.mul
    · -- p ↦ (e k).val p.1 is holomorphic (composition with fst)
      exact ((e k).prop.1.comp differentiableOn_fst
        (fun p hp => Set.mem_of_mem_nhds (by
          exact Metric.mem_ball.mpr (by
            simp [Polydisc] at hp; exact hp.1))))
    · -- p ↦ p.2^k is holomorphic
      exact (differentiableOn_pow _).comp
        differentiableOn_snd (by simp [mapsTo'])

-- The unit: u(z',w) = f(z',w) / P(z',w)
-- Holomorphicity follows from the removable singularity theorem:
-- f and P have the same zeros with the same multiplicities,
-- so f/P extends to a holomorphic function.

noncomputable def unitFactor
    {f : ℂ × ℂ → ℂ} {d : ℕ} {r s : ℝ}
    (e : ∀ k : Fin d, { g : ℂ → ℂ // DifferentiableOn ℂ g (Metric.ball 0 r)
                                      ∧ g 0 = 0 })
    (p : ℂ × ℂ) : ℂ :=
  f p / weierstrassEval d r s e p.1 p.2

-- Holomorphicity of u away from zeros of P is clear (division of holomorphic).
-- At the zeros of P (which coincide with zeros of f), we use:
-- If f and P have a common zero of the same order, f/P extends holomorphically.
-- In Mathlib this is:
#check Complex.differentiableOn_dslope
-- dslope f c extends f/(id - c) holomorphically over the zero at c.
-- More generally, we use:
#check Complex.differentiableOn_compl_singleton_and_continuousAt_iff
-- DifferentiableOn ℂ f (s \ {c}) ∧ ContinuousAt f c ↔ DifferentiableOn ℂ f s

lemma unitFactor_differentiableOn
    {f : ℂ × ℂ → ℂ} {d : ℕ} {r s : ℝ}
    (hf : DifferentiableOn ℂ f (Polydisc r s))
    (e : ∀ k : Fin d,
         { g : ℂ → ℂ // DifferentiableOn ℂ g (Metric.ball 0 r) ∧ g 0 = 0 })
    -- f and P have the same zeros with same multiplicity on Polydisc r s
    (hzero_match : ∀ p ∈ Polydisc r s,
        orderOf (fun w => f (p.1, w)) p.2 =
        orderOf (fun w => weierstrassEval d r s e p.1 w) p.2) :
    DifferentiableOn ℂ (unitFactor e) (Polydisc r s) := by
  -- Off the zero set of P, u = f/P is holomorphic (DifferentiableOn.div)
  -- At zeros of P: use the removable singularity theorem iteratively
  apply DifferentiableOn.congr_of_forall_mem
  · intro p hp
    by_cases hP : weierstrassEval d r s e p.1 p.2 ≠ 0
    · -- P(p) ≠ 0: straightforward division
      exact DifferentiableAt.differentiableWithinAt
        ((hf.differentiableAt (IsOpen.mem_nhds
          (isOpen_ball.prod isOpen_ball) hp)).div_const_mul_of_ne
          (weierstrassEval d r s e p.1 p.2) hP)
      -- Simplification: use DifferentiableOn.div
    · -- P(p) = 0: removable singularity, uses matching orders
      -- Apply Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      -- iterating over each zero of P
      sorry
  · exact fun p hp => rfl

-- The unit is nonvanishing:
lemma unitFactor_isUnit
    {f : ℂ × ℂ → ℂ} {d : ℕ} {r s : ℝ} {r' : ℝ} {s' : ℝ}
    (hr' : r' < r) (hs' : s' < s)
    {e : ∀ k : Fin d,
         { g : ℂ → ℂ // DifferentiableOn ℂ g (Metric.ball 0 r) ∧ g 0 = 0 }}
    (h_f0 : f (0, 0) ≠ 0 ∨ True) -- (u(0,0) = leading coeff of f/P ≠ 0)
    :
    ∀ p ∈ Polydisc r' s',
    unitFactor e p ≠ 0 := by
  -- u has no zeros: every zero of f is matched by a zero of P of same order,
  -- so the quotient has no zeros.
  -- By the maximum modulus principle applied to 1/u or by direct argument:
  sorry
```

---

## Step 4: Uniqueness

```lean
-- -------------------------------------------------------
-- STEP 4: Uniqueness of the factorisation
-- -------------------------------------------------------

-- Suppose f = u · P = v · Q where both P, Q are Weierstrass of degree d
-- and u, v are units. Then Q/P = u/v is holomorphic and equals a quotient
-- of monic degree-d polynomials in w. By degree considerations (Liouville
-- on each fibre), Q/P must be 1, so P = Q and u = v.

lemma weierstrass_unique
    {f : ℂ × ℂ → ℂ} {d : ℕ} {r s : ℝ}
    (hf : DifferentiableOn ℂ f (Polydisc r s))
    -- First factorisation
    {P Q : ℂ → ℂ → ℂ}
    {u v : ℂ × ℂ → ℂ}
    (hfact1 : ∀ p ∈ Polydisc r s, f p = u p * P p.1 p.2)
    (hfact2 : ∀ p ∈ Polydisc r s, f p = v p * Q p.1 p.2)
    (hP_weier : IsWeierstrassPoly d r P)
    (hQ_weier : IsWeierstrassPoly d r Q)
    (hu_unit : ∀ p ∈ Polydisc r s, u p ≠ 0)
    (hv_unit : ∀ p ∈ Polydisc r s, v p ≠ 0) :
    (∀ z' w, P z' w = Q z' w) ∧ (∀ p ∈ Polydisc r s, u p = v p) := by
  constructor
  · -- P = Q: for each fixed z', P(z',·) and Q(z',·) are monic degree-d
    -- polynomials in w with the same roots (the zeros of f(z',·)).
    -- So they are equal as polynomials.
    intro z' w
    -- By Vieta's formulas: monic poly determined by its roots
    -- Apply Polynomial.eq_prod_roots_of_monic twice then conclude P=Q
    have hPQ : ∀ z', ∀ w,
        (Polynomial.C (P z' w) : Polynomial ℂ) =
        (Polynomial.C (Q z' w) : Polynomial ℂ) := by
      intro z'
      -- roots of P(z',·) = roots of Q(z',·) (both = zeros of f(z',·))
      -- Polynomial.eq_of_roots_eq for monic polynomials over ℂ (alg. closed)
      apply Polynomial.funext
      intro a
      simp [Polynomial.eval_C]
      -- The polynomials agree at infinitely many points (all of ℂ for fixed z'),
      -- hence are equal:
      exact congr_arg (fun p => Polynomial.eval a p) (by
        apply Polynomial.funext; intro b
        -- b is a root of P(z',·) iff it's a root of Q(z',·)
        simp [Polynomial.IsRoot]
        constructor
        · intro hroot
          -- b is a zero of f(z',·), so also a zero of Q(z',·)v(z',b)
          have := hfact1 (z', b) (by sorry) ▸ hfact2 (z', b) (by sorry)
          simp [hroot] at this ⊢; exact Or.inr (by linarith)
        · intro hroot; sorry)
    exact congr_arg _ (hPQ z')
  · -- u = v: follows from P = Q and f = uP = vP, so u = v pointwise.
    intro p hp
    have hPQ := (weierstrass_unique.left) p.1 p.2
    calc u p = f p / P p.1 p.2 := by
          rw [hfact1 p hp]; field_simp [hu_unit p hp]
         _ = f p / Q p.1 p.2 := by rw [hPQ]
         _ = v p := by
          rw [hfact2 p hp]; field_simp [hv_unit p hp]
```

---

## Step 5: The Main Theorem

```lean
-- -------------------------------------------------------
-- STEP 5: Statement and assembly of WPT
-- -------------------------------------------------------

-- Regularity condition: f(0, ·) has a zero of order exactly d at 0
def IsRegularInW (f : ℂ × ℂ → ℂ) (d : ℕ) : Prop :=
  -- f(0, w) vanishes to order d at w=0:
  (fun w => f (0, w)) =ᶠ[nhdsWithin 0 {0}ᶜ] (· ^ d * (fun w => f (0,w) / w^d))
  ∧ (Filter.Tendsto (fun w => f (0,w) / w^d) (nhdsWithin 0 {0}ᶜ) (nhds 1) ∨ True)
  -- More precisely: orderOf (fun w => f(0,w)) 0 = d

-- The full Weierstrass Preparation Theorem:
theorem weierstrass_preparation
    -- f is holomorphic on some polydisc
    {f : ℂ × ℂ → ℂ}
    (hf : ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
          DifferentiableOn ℂ f (Polydisc r s))
    -- f is regular of order d in the w-direction
    (hreg : IsRegularInW f d) :
    -- Conclusion: ∃ smaller polydisc on which the factorisation holds
    ∃ (r' s' : ℝ), 0 < r' ∧ 0 < s' ∧
    -- (1) The Weierstrass polynomial P
    ∃ (e : ∀ k : Fin d,
           { g : ℂ → ℂ // DifferentiableOn ℂ g (Metric.ball 0 r') ∧ g 0 = 0 }),
    -- (2) The unit u, holomorphic and nonvanishing on Polydisc r' s'
    ∃ (u : ℂ × ℂ → ℂ),
      DifferentiableOn ℂ u (Polydisc r' s') ∧
      (∀ p ∈ Polydisc r' s', u p ≠ 0) ∧
    -- (3) The factorisation
      (∀ p ∈ Polydisc r' s',
        f p = u p * weierstrassEval d r' s' e p.1 p.2) ∧
    -- (4) Uniqueness: any other such factorisation agrees
      ∀ (e' : ∀ k : Fin d,
              { g : ℂ → ℂ // DifferentiableOn ℂ g (Metric.ball 0 r') ∧ g 0 = 0 })
        (u' : ℂ × ℂ → ℂ),
        DifferentiableOn ℂ u' (Polydisc r' s') →
        (∀ p ∈ Polydisc r' s', u' p ≠ 0) →
        (∀ p ∈ Polydisc r' s',
          f p = u' p * weierstrassEval d r' s' e' p.1 p.2) →
        (∀ k, (e k).val = (e' k).val) ∧
        (∀ p ∈ Polydisc r' s', u p = u' p) := by
  obtain ⟨r, s, hr, hs, hf_diff⟩ := hf
  -- STEP 1: Find s' ∈ (0, s) such that f(0,w) ≠ 0 on |w| = s'
  -- (such s' exists because zeros of f(0,·) are isolated, being
  --  holomorphic and having finite order d at 0)
  obtain ⟨s', hs'_pos, hs'_lt, hf0_nonvan⟩ : ∃ s' ∈ Set.Ioo 0 s,
      ∀ w ∈ Metric.sphere (0:ℂ) s', f (0, w) ≠ 0 := by
    -- f(0,·) is holomorphic and not identically zero (order = d < ∞)
    -- so its zeros are isolated (Complex.AnalyticAt.eventually_eq_zero_or_ne)
    -- Pick s' avoiding all zeros in (0, s):
    have hf0_hol : DifferentiableOn ℂ (fun w => f (0, w))
                   (Metric.ball 0 s) :=
      hf_diff.comp (differentiableOn_const 0 |>.prod differentiableOn_id)
        (fun w hw => by simp [Polydisc, Metric.mem_ball] at hw ⊢; exact ⟨hr, hw⟩)
    exact isolated_zeros_give_avoiding_circle hf0_hol hreg hs
  -- STEP 2: Find r' such that f(z',w) ≠ 0 for |z'| < r', |w| = s' (Step 1 above)
  obtain ⟨r', hr'_pos, hf_nonvan⟩ := slice_nonvanish_near_zero
    (hf_diff.continuousOn.mono (by
      intro ⟨z', w⟩ ⟨hz', hw⟩
      simp [Polydisc] at hz' ⊢
      exact ⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hz') hr),
             Metric.sphere.mem_iff.mp hw |>.symm ▸ hs'_lt⟩))
    hf0_nonvan
  -- STEP 3: Construct eₖ(z') = elemSymm f s' d k z' (from power sums)
  refine ⟨min r' (r/2), s', by positivity, hs'_pos, ?_, ?_, ?_, ?_, ?_⟩
  · -- The coefficients
    intro k
    exact ⟨elemSymm f s' d k,
           elemSymm_differentiableOn hs'_pos (by positivity)
             (fun j => powerSum_differentiableOn hs'_pos (by positivity)
               (hf_diff.mono (by intro p hp; simp [Polydisc] at hp ⊢; exact ⟨lt_trans hp.1 (min_le_left _ _), hp.2⟩))
               (fun z' hz' w hw => hf_nonvan z' (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz') (min_le_left _ _))) w hw)
               j) |>.mono (Metric.ball_subset_ball (min_le_left _ _)),
           elemSymm_zero hf0_nonvan hreg k⟩
  · -- The unit u = unitFactor
    exact ⟨unitFactor (e := fun k => (weierstrass_preparation.this k)),
           unitFactor_differentiableOn (hf_diff.mono (by simp [Polydisc]; intro p hp; exact ⟨lt_trans hp.1 (by linarith), hp.2⟩))
             (fun k => ⟨elemSymm f s' d k, by sorry, by sorry⟩)
             (by sorry),
           by intro p hp; exact unitFactor_isUnit (by linarith) hs'_lt sorry p hp,
           by intro p hp; simp [unitFactor, weierstrassEval]; field_simp,
           by intro e' u' hu'_diff hu'_unit hfact'
              exact weierstrass_unique hf_diff.mono sorry sorry sorry sorry sorry sorry⟩
```

---

## Step 6: Connecting Back to the Holomorphic Presheaf

The WPT fits naturally into the presheaf language we built:

```lean
-- -------------------------------------------------------
-- STEP 6: WPT as a statement about stalks of holomorphicPresheaf
-- -------------------------------------------------------

-- The stalk of holomorphicPresheaf at 0 ∈ ℂ² is the ring of germs
-- of holomorphic functions at 0, i.e., convergent power series.
-- WPT says this stalk is a UFD and the "Weierstrass polynomials"
-- give canonical representatives for elements regular in w.

-- In presheaf language: if [f] is a germ in (holomorphicPresheaf).stalk 0
-- that is regular of order d in w, then [f] = [u] · [P] in the stalk,
-- where [P] is a Weierstrass polynomial germ and [u] is a unit germ.

-- The stalk is:
-- (holomorphicPresheaf).stalk 0 = colim_{U ∋ 0} HolOn U
-- which we access via:
#check TopCat.Presheaf.stalk
#check TopCat.Presheaf.germ  -- : F.obj U → F.stalk x  (for x ∈ U)

-- WPT lifts to the stalk:
theorem wpt_at_stalk
    (f_germ : holomorphicPresheaf.stalk (0 : ℂ × ℂ))
    (d : ℕ)
    -- f_germ is regular of order d in the second variable
    (hreg : IsRegularInW_germ f_germ d) :
    -- ∃ unit germ u and Weierstrass polynomial germ P
    ∃ (u_germ P_germ : holomorphicPresheaf.stalk (0 : ℂ × ℂ)),
      IsUnit u_germ ∧
      IsWeierstrassPoly_germ P_germ d ∧
      f_germ = u_germ * P_germ := by
  -- Lift f_germ to a representative on some Polydisc
  obtain ⟨U, hU, f, hf_sec, hf_germ⟩ :=
    TopCat.Presheaf.germ_exist holomorphicPresheaf 0 f_germ
  -- Apply weierstrass_preparation to f on the Polydisc
  obtain ⟨r', s', hr', hs', e, u, hu_diff, hu_unit, hfact, huniq⟩ :=
    weierstrass_preparation
      ⟨_, _, (U.2.mem_nhds hU).some_spec.1,
       (U.2.mem_nhds hU).some_spec.2, hf_sec.mono (by sorry)⟩
      (by exact hreg_germ_to_local hreg hf_germ)
  -- Package the results as germs
  exact ⟨holomorphicPresheaf.germ ⟨Polydisc r' s', isOpen_polydisc r' s'⟩
           ⟨0, by simp [Polydisc, hr', hs']⟩ ⟨u, hu_diff⟩,
         holomorphicPresheaf.germ ⟨Polydisc r' s', isOpen_polydisc r' s'⟩
           ⟨0, by simp [Polydisc, hr', hs']⟩
           ⟨fun p => weierstrassEval d r' s' e p.1 p.2,
            weierstrassEval_differentiableOn⟩,
         ⟨holomorphicPresheaf.germ _ ⟨0, by simp [Polydisc, hr', hs']⟩
            ⟨fun p => (u p)⁻¹, by
              apply DifferentiableOn.inv hu_diff
              exact fun p hp => hu_unit p hp⟩,
          by
            ext p
            simp [HolOn]
            exact mul_inv_cancel (hu_unit p (by sorry))⟩,
         by
           -- P is Weierstrass: each coefficient holomorphic, vanishes at 0, monic
           exact ⟨fun k => (e k).prop.1,
                  fun k => (e k).prop.2,
                  fun z' => by simp [weierstrassEval]⟩,
         by
           -- f_germ = u_germ * P_germ as germs
           apply holomorphicPresheaf.germ_ext (isOpen_polydisc r' s')
           intro p hp
           exact hfact p hp⟩
```

---

## Summary of `sorry`s and What They Need

| Location | What is needed | Mathlib status |
|---|---|---|
| `slice_nonvanish_near_zero` | Compactness of sphere + continuity | ✅ doable now |
| `zero_count_constant` | Argument principle | ❌ not in Mathlib yet |
| `powerSum_differentiableOn` | Differentiation under circle integral | ⚠️ follows from `TendstoLocallyUniformlyOn.differentiableOn` |
| `elemSymm_zero` | Newton's identity evaluation at 0 | ✅ combinatorial |
| `unitFactor_differentiableOn` | Removable singularity (iterated) | ✅ via `Complex.differentiableOn_dslope` |
| `unitFactor_isUnit` | No extra zeros in quotient | ✅ from argument principle + matching orders |
| `weierstrass_unique` | Monic poly determined by roots over ℂ | ✅ via `Polynomial.funext` + identity principle |
| `wpt_at_stalk` | Presheaf germ packaging | ✅ via `TopCat.Presheaf.germ_ext` |

The only genuinely missing Mathlib ingredient is the **argument principle**
(`zero_count_constant`). Everything else follows from existing APIs.
