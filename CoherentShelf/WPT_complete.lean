import Mathlib
import Ray.Hartogs.Osgood

/-!
# Weierstrass Preparation Theorem — Lean 4 Proof

The Weierstrass Preparation Theorem states that a holomorphic function
`f(z', w)` that is *regular of order `d`* in `w` can be factored as
`f = u · P` on a polydisc, where `P` is a Weierstrass polynomial of
degree `d` (monic with holomorphic coefficients vanishing at the
origin) and `u` is a holomorphic unit (nowhere vanishing).
-/

open Complex Set Metric Filter Topology
open scoped BigOperators NNReal ENNReal

noncomputable section

-- ============================================================
-- §0  BASIC SETUP
-- ============================================================

/-- Open polydisc around the origin in ℂ². -/
def Polydisc (r s : ℝ) : Set (ℂ × ℂ) :=
  ball (0 : ℂ) r ×ˢ ball (0 : ℂ) s

lemma isOpen_polydisc (r s : ℝ) : IsOpen (Polydisc r s) :=
  isOpen_ball.prod isOpen_ball

lemma polydisc_mem_iff {r s : ℝ} {p : ℂ × ℂ} :
    p ∈ Polydisc r s ↔ ‖p.1‖ < r ∧ ‖p.2‖ < s := by
  simp [Polydisc, mem_prod, mem_ball, dist_zero_right]

lemma polydisc_subset {r₁ s₁ r₂ s₂ : ℝ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    Polydisc r₁ s₁ ⊆ Polydisc r₂ s₂ :=
  Set.prod_mono (ball_subset_ball hr) (ball_subset_ball hs)

-- ============================================================
-- §1  SLICE NON-VANISHING NEAR ZERO
-- ============================================================

lemma slice_nonvanish_near_zero
    {f : ℂ × ℂ → ℂ}
    {R S s : ℝ} (hs : 0 < s) (hsS : s < S) (hR : 0 < R)
    (hf_cont : ContinuousOn f (Polydisc R S))
    (hf_nonvan : ∀ w ∈ sphere (0 : ℂ) s, f (0, w) ≠ 0) :
    ∃ r > 0, r ≤ R ∧ ∀ z' ∈ ball (0 : ℂ) r,
             ∀ w ∈ sphere (0 : ℂ) s, f (z', w) ≠ 0 := by
  obtain ⟨U, hU_open, hU_subset⟩ : ∃ U : Set (ℂ × ℂ), IsOpen U ∧ {0} ×ˢ sphere 0 s ⊆ U ∧ ∀ p ∈ U, f p ≠ 0 := by
    have h_cont : ∀ p ∈ {0} ×ˢ sphere 0 s, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, f q ≠ 0 := by
      intro p hp
      have := hf_cont.continuousAt (IsOpen.mem_nhds (isOpen_polydisc _ _) (show p ∈ Polydisc R S from ?_))
      · exact Exists.imp (by tauto) (mem_nhds_iff.mp (this.eventually_ne (show f p ≠ 0 from by aesop)))
      · exact ⟨mem_ball_zero_iff.mpr (by aesop), mem_ball_zero_iff.mpr (by aesop)⟩
    choose! U hU using h_cont
    exact ⟨⋃ p ∈ {0} ×ˢ sphere 0 s, U p, isOpen_biUnion fun p hp => hU p hp |>.1,
      fun p hp => Set.mem_iUnion₂.2 ⟨p, hp, hU p hp |>.2.1⟩,
      fun p hp => by rcases Set.mem_iUnion₂.1 hp with ⟨q, hq, hpq⟩; exact hU q hq |>.2.2 p hpq⟩
  obtain ⟨r, hr⟩ : ∃ r > 0, Metric.thickening r ({0} ×ˢ sphere 0 s) ⊆ U := by
    apply_rules [IsCompact.exists_thickening_subset_open]
    · exact isCompact_singleton.prod (isCompact_sphere _ _)
    · exact hU_subset.1
  refine ⟨Min.min R r / 2, ?_, ?_, ?_⟩ <;> norm_num [hr.1]
  · linarith
  · linarith [min_le_left R r, min_le_right R r]
  · intro z' hz' w hw
    specialize hr
    replace hr := Set.mem_of_subset_of_mem hr.2
      (show (z', w) ∈ thickening r ({0} ×ˢ sphere 0 s) from ?_)
    · aesop
    · refine mem_thickening_iff.mpr ?_
      exact ⟨⟨0, w⟩, by aesop, by simpa [hw] using by linarith [min_le_left R r, min_le_right R r]⟩

-- ============================================================
-- §2  ISOLATED ZEROS → AVOIDING CIRCLE
-- ============================================================

lemma isolated_zero_gives_avoiding_circle
    {g : ℂ → ℂ} {S : ℝ} (hS : 0 < S)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) S))
    (hg_ne : ¬ ∀ᶠ w in nhds 0, g w = 0) :
    ∃ s ∈ Ioo 0 S, ∀ w ∈ sphere (0 : ℂ) s, g w ≠ 0 := by
  have h_isolated_zeros : ∃ δ > 0, ∀ w, 0 < ‖w‖ ∧ ‖w‖ < δ → g w ≠ 0 := by
    have := AnalyticAt.eventually_eq_zero_or_eventually_ne_zero
      (show AnalyticAt ℂ g 0 from ?_)
    · obtain h | h := this
      · contradiction
      · rcases Metric.mem_nhdsWithin_iff.mp h with ⟨δ, δ_pos, hδ⟩
        exact ⟨δ, δ_pos, fun w hw => hδ ⟨mem_ball_zero_iff.mpr hw.2, by aesop⟩⟩
    · exact hg.analyticAt (Metric.ball_mem_nhds _ hS)
  simp +zetaDelta at *
  obtain ⟨δ, hδ_pos, hδ⟩ := h_isolated_zeros
  exact ⟨Min.min δ S / 2, ⟨by positivity, by linarith [min_le_left δ S, min_le_right δ S]⟩,
    fun w hw => hδ w (by rintro rfl; norm_num at hw; linarith [lt_min hδ_pos hS])
      (by linarith [min_le_left δ S, min_le_right δ S])⟩

-- ============================================================
-- §3  THE WEIERSTRASS POLYNOMIAL
-- ============================================================

/-- A Weierstrass polynomial of degree `d` with holomorphic
    coefficients on `ball(0,r)`, each vanishing at 0. -/
structure WPoly (d : ℕ) (r : ℝ) where
  coeff     : Fin d → ℂ → ℂ
  coeff_hol : ∀ k, DifferentiableOn ℂ (coeff k) (ball (0 : ℂ) r)
  coeff_zero: ∀ k, coeff k 0 = 0

/-- Evaluation of a Weierstrass polynomial `P(z', w)`. -/
def WPoly.eval {d r} (P : WPoly d r) (z' w : ℂ) : ℂ :=
  w ^ d + ∑ k : Fin d, P.coeff k z' * w ^ (k : ℕ)

lemma WPoly.eval_at_zero {d r} (P : WPoly d r) (w : ℂ) :
    P.eval 0 w = w ^ d := by
  simp [WPoly.eval, P.coeff_zero]

lemma WPoly.eval_differentiableOn_fst {d r} (P : WPoly d r) (w : ℂ) :
    DifferentiableOn ℂ (fun z' => P.eval z' w) (ball (0 : ℂ) r) := by
  unfold WPoly.eval
  apply DifferentiableOn.add (differentiableOn_const _)
  intro z hz
  have : (fun z' => ∑ k : Fin d, P.coeff k z' * w ^ (k : ℕ)) =
    (∑ k : Fin d, fun z' => P.coeff k z' * w ^ (k : ℕ)) := by
    ext z'; simp [Finset.sum_apply]
  rw [this]
  exact DifferentiableWithinAt.sum (fun k _ =>
    ((P.coeff_hol k) z hz).mul (differentiableWithinAt_const _))

/-- The difference P - Q of two Weierstrass polynomials of degree d is a
    "polynomial" of degree < d in w. -/
lemma WPoly.eval_sub {d r} (P Q : WPoly d r) (z' w : ℂ) :
    P.eval z' w - Q.eval z' w =
    ∑ k : Fin d, (P.coeff k z' - Q.coeff k z') * w ^ (k : ℕ) := by
  simp [WPoly.eval, Finset.sum_sub_distrib, sub_mul]

-- ============================================================
-- §4  POLYNOMIAL IDENTITY PRINCIPLE
-- ============================================================

/-- A polynomial of degree < n that vanishes on ball(0,s) with s > 0
    must be the zero polynomial. -/
lemma poly_sum_eq_zero_of_vanish_on_ball
    {n : ℕ} {c : Fin n → ℂ} {s : ℝ} (hs : 0 < s)
    (hvan : ∀ w ∈ ball (0 : ℂ) s, ∑ k : Fin n, c k * w ^ (k : ℕ) = 0) :
    ∀ k : Fin n, c k = 0 := by
  have h_poly_zero : ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) = 0 := by
    have h_poly_zero : Set.Infinite {w : ℂ | ∑ k : Fin n, c k * w ^ (k : ℕ) = 0} := by
      have h_inf : Set.Infinite (ball (0 : ℂ) s) := by
        have h_inf : Set.Infinite (Set.image (fun x : ℝ => x : ℝ → ℂ) (Set.Ioo 0 s)) := by
          exact Set.Infinite.image (fun x => by aesop) (Set.Ioo_infinite hs)
        exact h_inf.mono fun x hx => by rcases hx with ⟨x, hx, rfl⟩; simpa [abs_of_pos hx.1] using hx.2
      exact h_inf.mono hvan
    exact Classical.not_not.1 fun h => h_poly_zero <| Set.Finite.subset
      (Polynomial.roots (∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ))
        |> Multiset.toFinset |> Finset.finite_toSet)
      fun x hx => by simp_all +decide [Polynomial.eval_finset_sum]
  intro k
  replace h_poly_zero := congr_arg (fun p => p.coeff (k : ℕ)) h_poly_zero
  simp_all +decide [Polynomial.coeff_X_pow]
  simp_all +decide [Fin.val_inj]

/-- If a polynomial sum vanishes on an open ball, it vanishes everywhere. -/
lemma poly_sum_vanish_everywhere
    {n : ℕ} {c : Fin n → ℂ} {s : ℝ} (hs : 0 < s)
    (hvan : ∀ w ∈ ball (0 : ℂ) s, ∑ k : Fin n, c k * w ^ (k : ℕ) = 0) :
    ∀ w : ℂ, ∑ k : Fin n, c k * w ^ (k : ℕ) = 0 := by
  have hc := poly_sum_eq_zero_of_vanish_on_ball hs hvan
  intro w; simp [hc]

/-! ### §4a  Roots stay inside `ball(0,s)` for small `z'`

Since every coefficient is continuous and vanishes at `0`, for `z'` near `0`
we have `‖c_k(z')‖ < s^(d-k)/(d+1)`.  Then for `‖w‖ ≥ s`,
`‖∑ c_k w^k‖ ≤ d·‖w‖^d/(d+1) < ‖w‖^d`, so `P(z',w) ≠ 0`. -/
lemma WPoly.eval_ne_zero_of_small {d : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (P : WPoly d r) :
    ∃ δ > 0, ∀ z' ∈ ball (0 : ℂ) δ, ∀ w : ℂ, s ≤ ‖w‖ → P.eval z' w ≠ 0 := by
  have hev : ∀ᶠ z' in 𝓝 (0 : ℂ), ∀ k : Fin d,
      ‖P.coeff k z'‖ < s ^ (d - (k : ℕ)) / ((d : ℝ) + 1) := by
    refine Filter.eventually_all.2 fun k => ?_
    have hc : ContinuousAt (P.coeff k) 0 :=
      (P.coeff_hol k).continuousOn.continuousAt (ball_mem_nhds 0 hr)
    have hpos : (0 : ℝ) < s ^ (d - (k : ℕ)) / ((d : ℝ) + 1) := by positivity
    filter_upwards [hc.eventually_mem (ball_mem_nhds (P.coeff k 0) hpos)] with z hz
    simpa [P.coeff_zero k] using hz
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨δ, hδ, fun z' hz' w hw => ?_⟩
  have hc := hball z' hz'
  have hterm : ∀ k : Fin d,
      ‖P.coeff k z' * w ^ (k : ℕ)‖ ≤ ‖w‖ ^ d / ((d : ℝ) + 1) := by
    intro k
    have hk : (k : ℕ) ≤ d := k.isLt.le
    rw [norm_mul, norm_pow]
    calc ‖P.coeff k z'‖ * ‖w‖ ^ (k : ℕ)
        ≤ (s ^ (d - (k : ℕ)) / ((d : ℝ) + 1)) * ‖w‖ ^ (k : ℕ) := by
          gcongr; exact (hc k).le
      _ ≤ (‖w‖ ^ (d - (k : ℕ)) / ((d : ℝ) + 1)) * ‖w‖ ^ (k : ℕ) := by gcongr
      _ = ‖w‖ ^ d / ((d : ℝ) + 1) := by
          rw [div_mul_eq_mul_div, ← pow_add, Nat.sub_add_cancel hk]
  have hsum : ‖∑ k : Fin d, P.coeff k z' * w ^ (k : ℕ)‖ < ‖w‖ ^ d := by
    have hwpos : (0 : ℝ) < ‖w‖ ^ d := pow_pos (lt_of_lt_of_le hs hw) d
    calc ‖∑ k : Fin d, P.coeff k z' * w ^ (k : ℕ)‖
        ≤ ∑ k : Fin d, ‖P.coeff k z' * w ^ (k : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, ‖w‖ ^ d / ((d : ℝ) + 1) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = (d : ℝ) * (‖w‖ ^ d / ((d : ℝ) + 1)) := by simp
      _ < ‖w‖ ^ d := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith
  intro h0
  have h0' : w ^ d + ∑ k : Fin d, P.coeff k z' * w ^ (k : ℕ) = 0 := h0
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0')
  rw [norm_pow, norm_neg] at h1
  linarith

/-! ### §4b  Polynomial roots ↔ analytic vanishing order -/

/-- For a nonzero complex polynomial, the analytic order of `w ↦ p(w)` at `a`
    equals the root multiplicity of `a`. -/
lemma Polynomial.analyticOrderAt_eval_eq_rootMultiplicity
    {p : Polynomial ℂ} (hp : p ≠ 0) (a : ℂ) :
    analyticOrderAt (fun w => p.eval w) a = p.rootMultiplicity a := by
  obtain ⟨g, hpg, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hga : g.eval a ≠ 0 := fun h => hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  generalize p.rootMultiplicity a = m at hpg ⊢
  subst hpg
  have hfun : (fun w => ((Polynomial.X - Polynomial.C a) ^ m * g).eval w) =
      ((· - a) ^ m) * (fun w => g.eval w) := by
    funext w; simp
  -- State the order of `g` with an explicit function: `Or.inr hga` alone lets
  -- unification read `eval a g` as `(eval a) g`, i.e. the wrong `f` and `z₀`.
  have hg0 : analyticOrderAt (fun w => g.eval w) a = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr hga)
  rw [hfun, analyticOrderAt_mul (by fun_prop) (g.differentiable.analyticAt a),
    analyticOrderAt_centeredMonomial, hg0, add_zero]

/-- Two monic complex polynomials whose roots all lie in an open set `U`, and
    which differ on `U` by a nonvanishing holomorphic factor, are equal. -/
lemma Polynomial.eq_of_eq_mul_unit {p q : Polynomial ℂ} (hp : p.Monic) (hq : q.Monic)
    {U : Set ℂ} (hU : IsOpen U)
    (hpU : ∀ a, p.IsRoot a → a ∈ U) (hqU : ∀ a, q.IsRoot a → a ∈ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) (hh0 : ∀ w ∈ U, h w ≠ 0)
    (hpq : ∀ w ∈ U, p.eval w = h w * q.eval w) : p = q := by
  classical
  have hmult : ∀ a, p.rootMultiplicity a = q.rootMultiplicity a := by
    intro a
    by_cases ha : a ∈ U
    · have hUa : U ∈ 𝓝 a := hU.mem_nhds ha
      have hev : (fun w => p.eval w) =ᶠ[𝓝 a] (h * fun w => q.eval w) :=
        Filter.eventually_of_mem hUa fun w hw => hpq w hw
      have key := analyticOrderAt_congr hev
      have hh_ord : analyticOrderAt h a = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr (hh0 a ha))
      rw [analyticOrderAt_mul (hh.analyticAt hUa) (q.differentiable.analyticAt a),
        hh_ord, zero_add,
        Polynomial.analyticOrderAt_eval_eq_rootMultiplicity hp.ne_zero,
        Polynomial.analyticOrderAt_eval_eq_rootMultiplicity hq.ne_zero] at key
      exact_mod_cast key
    · rw [Polynomial.rootMultiplicity_eq_zero (fun h' => ha (hpU a h')),
        Polynomial.rootMultiplicity_eq_zero (fun h' => ha (hqU a h'))]
  have hroots : p.roots = q.roots :=
    Multiset.ext.mpr fun a => by rw [Polynomial.count_roots, Polynomial.count_roots, hmult]
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp,
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hq, hroots]

/-- The fibre `w ↦ P(z',w)` as a genuine polynomial. -/
def WPoly.toPoly {d : ℕ} {r : ℝ} (P : WPoly d r) (z' : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (P.coeff k z') * Polynomial.X ^ (k : ℕ)

lemma WPoly.toPoly_monic {d : ℕ} {r : ℝ} (P : WPoly d r) (z' : ℂ) :
    (P.toPoly z').Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt (fun k => P.coeff k z'))

lemma WPoly.eval_toPoly {d : ℕ} {r : ℝ} (P : WPoly d r) (z' w : ℂ) :
    (P.toPoly z').eval w = P.eval z' w := by
  simp [WPoly.toPoly, WPoly.eval, Polynomial.eval_finset_sum]

/-- Fibrewise uniqueness: if both `P(z',·)` and `Q(z',·)` have no zeros on
    `‖w‖ ≥ s` and `u·P = v·Q` on `ball(0,s)` with `u, v` nonvanishing
    holomorphic, then `P(z',·) = Q(z',·)`. -/
lemma WPoly.eval_eq_of_unit_eq_fiber {d : ℕ} {r s : ℝ}
    (P Q : WPoly d r) (z' : ℂ)
    (hPout : ∀ w : ℂ, s ≤ ‖w‖ → P.eval z' w ≠ 0)
    (hQout : ∀ w : ℂ, s ≤ ‖w‖ → Q.eval z' w ≠ 0)
    {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) s))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) s))
    (hu0 : ∀ w ∈ ball (0 : ℂ) s, u w ≠ 0)
    (hv0 : ∀ w ∈ ball (0 : ℂ) s, v w ≠ 0)
    (huv : ∀ w ∈ ball (0 : ℂ) s, u w * P.eval z' w = v w * Q.eval z' w) :
    ∀ w : ℂ, P.eval z' w = Q.eval z' w := by
  have key : P.toPoly z' = Q.toPoly z' := by
    refine Polynomial.eq_of_eq_mul_unit (P.toPoly_monic z') (Q.toPoly_monic z')
      isOpen_ball ?_ ?_ (hv.div hu hu0) (fun w hw => div_ne_zero (hv0 w hw) (hu0 w hw)) ?_
    · intro a ha
      by_contra hna
      rw [mem_ball_zero_iff, not_lt] at hna
      exact hPout a hna (by rw [← WPoly.eval_toPoly]; exact ha.eq_zero)
    · intro a ha
      by_contra hna
      rw [mem_ball_zero_iff, not_lt] at hna
      exact hQout a hna (by rw [← WPoly.eval_toPoly]; exact ha.eq_zero)
    · intro w hw
      -- `hv.div hu hu0` produces the Pi quotient `v / u`; unfold it with `show`
      rw [WPoly.eval_toPoly, WPoly.eval_toPoly]
      show P.eval z' w = v w / u w * Q.eval z' w
      rw [div_mul_eq_mul_div, eq_div_iff (hu0 w hw)]
      linear_combination huv w hw
  intro w
  rw [← WPoly.eval_toPoly P z' w, key, WPoly.eval_toPoly]

/-! ### §4c  Key lemma for uniqueness

If `u·P = v·Q` on a polydisc with `u`, `v` nonvanishing holomorphic, then
`P = Q` on the polydisc.  No argument principle is needed:

1. for `z'` near `0`, all roots of `P(z',·)` and `Q(z',·)` lie in `ball(0,s')`
   (§4a), so `P(z',·) = Q(z',·)` by comparing root multiplicities (§4b);
2. hence the coefficients agree near `0`, and by the identity theorem
   they agree on the whole connected ball `ball(0,r')`. -/
lemma wpoly_diff_zero_of_unit_eq
    {d : ℕ} {r' s' : ℝ} (hs' : 0 < s') (hr' : 0 < r')
    {P Q : WPoly d r'} {u v : ℂ × ℂ → ℂ}
    (hu_hol : DifferentiableOn ℂ u (Polydisc r' s'))
    (hv_hol : DifferentiableOn ℂ v (Polydisc r' s'))
    (hUPVQ : ∀ p ∈ Polydisc r' s',
        u p * P.eval p.1 p.2 = v p * Q.eval p.1 p.2)
    (hu_unit : ∀ p ∈ Polydisc r' s', u p ≠ 0)
    (hv_unit : ∀ p ∈ Polydisc r' s', v p ≠ 0) :
    ∀ z' ∈ ball (0 : ℂ) r', ∀ w ∈ ball (0 : ℂ) s', P.eval z' w = Q.eval z' w := by
  obtain ⟨δP, hδP, hP⟩ := P.eval_ne_zero_of_small hr' hs'
  obtain ⟨δQ, hδQ, hQ⟩ := Q.eval_ne_zero_of_small hr' hs'
  have hδ : 0 < min (min δP δQ) r' := lt_min (lt_min hδP hδQ) hr'
  -- Step 1: coefficients agree for small `z'`
  have hsmall : ∀ z' ∈ ball (0 : ℂ) (min (min δP δQ) r'), ∀ k : Fin d,
      P.coeff k z' = Q.coeff k z' := by
    intro z' hz' k
    have hzr : z' ∈ ball (0 : ℂ) r' := ball_subset_ball (min_le_right _ _) hz'
    have hzP : z' ∈ ball (0 : ℂ) δP :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz'
    have hzQ : z' ∈ ball (0 : ℂ) δQ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz'
    have hfib := WPoly.eval_eq_of_unit_eq_fiber P Q z' (hP z' hzP) (hQ z' hzQ)
      (u := fun w => u (z', w)) (v := fun w => v (z', w))
      (hu_hol.comp ((differentiableOn_const _).prodMk differentiableOn_id)
        fun w hw => ⟨hzr, hw⟩)
      (hv_hol.comp ((differentiableOn_const _).prodMk differentiableOn_id)
        fun w hw => ⟨hzr, hw⟩)
      (fun w hw => hu_unit _ ⟨hzr, hw⟩) (fun w hw => hv_unit _ ⟨hzr, hw⟩)
      (fun w hw => hUPVQ (z', w) ⟨hzr, hw⟩)
    have hvan : ∀ w ∈ ball (0 : ℂ) s',
        ∑ k : Fin d, (P.coeff k z' - Q.coeff k z') * w ^ (k : ℕ) = 0 := by
      intro w _
      rw [← WPoly.eval_sub P Q z' w, hfib w, sub_self]
    exact sub_eq_zero.mp (poly_sum_eq_zero_of_vanish_on_ball hs' hvan k)
  -- Step 2: identity theorem on the connected ball `ball(0,r')`
  have hcoeff : ∀ k : Fin d, ∀ z' ∈ ball (0 : ℂ) r', P.coeff k z' = Q.coeff k z' := by
    intro k
    have han : AnalyticOnNhd ℂ (fun z => P.coeff k z - Q.coeff k z) (ball (0 : ℂ) r') :=
      ((P.coeff_hol k).sub (Q.coeff_hol k)).analyticOnNhd isOpen_ball
    have hev : (fun z => P.coeff k z - Q.coeff k z) =ᶠ[𝓝 (0 : ℂ)] 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 hδ) fun z hz => by
        simp [hsmall z hz k]
    intro z' hz'
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self hr') hev hz'
    simpa [sub_eq_zero] using this
  -- Step 3: conclude
  intro z' hz' w _
  rw [← sub_eq_zero, WPoly.eval_sub]
  exact Finset.sum_eq_zero fun k _ => by rw [hcoeff k z' hz', sub_self, zero_mul]

-- ============================================================
-- §5  MAIN THEOREM
-- ============================================================

/-!
## Proof plan

For `z'` near `0` the slice `w ↦ f(z',w)` has no zeros on `‖w‖ = s'`.

* **D (fibre factorisation)**: `f(z',w) = ∏_{a ∈ m(z')} (w - a) · h(z',w)`,
  with `m(z')` the zeros in `ball(0,s')` and `h(z',·)` nonvanishing on the
  closed disc (`exists_zero_factorization`).
* **E (power sums)**: `p_j(z') = (2πi)⁻¹ ∮ w^j ∂_w f / f = ∑_{a ∈ m(z')} a^j`
  (`ZeroFactorization.moment`); `p_j` is holomorphic in `z'`
  (`differentiableOn_circleIntegral_param`).  With `j = 0`, `#m(z')` is a
  continuous ℕ-valued function, hence constantly `d`.
* **F (coefficients)**: by Newton's identities the coefficients of
  `∏ (X - a)` are fixed polynomials in `p_1, …, p_d` (`exists_newton_coeff`),
  hence holomorphic.  This gives the `WPoly`.
* **G (unit)**: `u(z',w) := (2πi)⁻¹ ∮ (ζ - w)⁻¹ f(z',ζ)/P(z',ζ) dζ` equals
  `h(z',w)` by Cauchy's formula; it is continuous and separately holomorphic,
  hence jointly holomorphic by **Osgood's lemma** (`ray`).

Every `sorry` below is an independent, self-contained lemma; the main
theorem itself is proved from them.
-/

/-- Membership in the polydisc, as balls (definitional). -/
lemma mem_polydisc' {r s : ℝ} {p : ℂ × ℂ} :
    p ∈ Polydisc r s ↔ p.1 ∈ ball (0 : ℂ) r ∧ p.2 ∈ ball (0 : ℂ) s := Iff.rfl

/-! ### §5.1  One-variable ingredients -/

/-- Strengthened version of `isolated_zero_gives_avoiding_circle`:
    the only zero of `g` in `closedBall(0,s)` is `0`. -/
lemma isolated_zero_punctured_disc
    {g : ℂ → ℂ} {S : ℝ} (hS : 0 < S)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) S))
    (hg_ne : ¬ ∀ᶠ w in 𝓝 0, g w = 0) :
    ∃ s ∈ Ioo 0 S, ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ s → g w ≠ 0 := by
  obtain h | h := (hg.analyticAt (ball_mem_nhds 0 hS)).eventually_eq_zero_or_eventually_ne_zero
  · exact absurd h hg_ne
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp h
    refine ⟨min (δ / 2) (S / 2), ⟨by positivity, by linarith [min_le_right (δ / 2) (S / 2)]⟩,
      fun w hw0 hws => hball ⟨?_, hw0⟩⟩
    rw [mem_ball_zero_iff]
    linarith [min_le_left (δ / 2) (S / 2)]

/-- Data of a fibrewise zero factorisation `g(w) = ∏_{a∈m} (w - a) · h(w)`. -/
structure ZeroFactorization (g : ℂ → ℂ) (s S : ℝ) (m : Multiset ℂ) (h : ℂ → ℂ) : Prop where
  mem_ball : ∀ a ∈ m, a ∈ ball (0 : ℂ) s
  hol      : DifferentiableOn ℂ h (ball (0 : ℂ) S)
  ne_zero  : ∀ w ∈ closedBall (0 : ℂ) s, h w ≠ 0
  eq       : ∀ w ∈ ball (0 : ℂ) S, g w = (m.map fun a => w - a).prod * h w

/-- **[TODO L1]** Extract the zeros inside `ball(0,s)`.
    Hint: `MeromorphicOn.extract_zeros_poles` (FactorizedRational.lean);
    `g ≢ 0` because it does not vanish on the sphere. -/
lemma exists_zero_factorization {g : ℂ → ℂ} {s S : ℝ} (hs : 0 < s) (hsS : s < S)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) S))
    (hsph : ∀ w ∈ sphere (0 : ℂ) s, g w ≠ 0) :
    ∃ (m : Multiset ℂ) (h : ℂ → ℂ), ZeroFactorization g s S m h := by
  sorry

/-- **[TODO L1b]** Generalised argument principle (k-th moment).
    Hint: `logDeriv` of the product, `circleIntegral.integral_sub_inv_of_mem_ball`
    / Cauchy's formula for `w^k/(w-a)`, Cauchy's theorem for `w^k h'/h`. -/
lemma ZeroFactorization.moment {g h : ℂ → ℂ} {s S : ℝ} {m : Multiset ℂ}
    (hF : ZeroFactorization g s S m h) (hs : 0 < s) (hsS : s < S) (k : ℕ) :
    (∮ w in C(0, s), w ^ k * (deriv g w / g w)) =
      (2 * Real.pi * I : ℂ) * (m.map fun a => a ^ k).sum := by
  sorry

/-- **[TODO L1c]** The multiplicity in `m` is the analytic order.
    Hint: `analyticOrderAt_mul`, `analyticOrderAt_centeredMonomial`. -/
lemma ZeroFactorization.analyticOrderAt_eq [DecidableEq ℂ] {g h : ℂ → ℂ} {s S : ℝ}
    {m : Multiset ℂ} (hF : ZeroFactorization g s S m h) (hsS : s < S)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) s) :
    analyticOrderAt g a = m.count a := by
  sorry

/-- **[TODO L4]** A continuous ℕ-valued function on a preconnected set is constant.
    Hint: `IsPreconnected.constant` with `DiscreteTopology ℕ`, after showing
    `ContinuousOn N U` from the continuity of its cast. -/
lemma natCast_eq_of_continuousOn {U : Set ℂ} (hU : IsPreconnected U) {N : ℂ → ℕ}
    (hN : ContinuousOn (fun z => (N z : ℂ)) U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    N a = N b := by
  sorry

/-! ### §5.2  Parametric circle integrals -/

/-- **[TODO L2]** Holomorphy of a parametric circle integral.
    Hint: `Mathlib/Analysis/Calculus/ParametricCircleIntegral.lean`, with the
    derivative bound from Cauchy estimates, or Fubini + Cauchy's formula. -/
lemma differentiableOn_circleIntegral_param {F : ℂ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ sphere (0 : ℂ) ρ))
    (hhol : ∀ w ∈ sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z => F z w) U) :
    DifferentiableOn ℂ (fun z => ∮ w in C(0, ρ), F z w) U := by
  sorry

/-- **[TODO L2']** Continuity of a parametric circle integral (compact circle,
    uniform continuity on `{x} × sphere`). -/
lemma continuousOn_circleIntegral_param {X : Type*} [TopologicalSpace X]
    {F : X → ℂ → ℂ} {U : Set X} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hcont : ContinuousOn (fun p : X × ℂ => F p.1 p.2) (U ×ˢ sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun x => ∮ w in C(0, ρ), F x w) U := by
  sorry

/-! ### §5.3  Two-variable ingredients -/

/-- Holomorphic on an open subset of `ℂ²` ⟹ analytic (Osgood, from `ray`). -/
lemma analyticOnNhd_of_differentiableOn_prod {f : ℂ × ℂ → ℂ} {s : Set (ℂ × ℂ)}
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) : AnalyticOnNhd ℂ f s := by
  refine osgood hs hf.continuousOn (fun z0 z1 hz => ?_) (fun z0 z1 hz => ?_)
  · have hU : IsOpen {z : ℂ | (z, z1) ∈ s} :=
      hs.preimage (continuous_id.prodMk continuous_const)
    refine DifferentiableOn.analyticAt (s := {z : ℂ | (z, z1) ∈ s}) ?_ (hU.mem_nhds hz)
    exact hf.comp (differentiableOn_id.prodMk (differentiableOn_const z1)) fun z hz => hz
  · have hU : IsOpen {z : ℂ | (z0, z) ∈ s} :=
      hs.preimage (continuous_const.prodMk continuous_id)
    refine DifferentiableOn.analyticAt (s := {z : ℂ | (z0, z) ∈ s}) ?_ (hU.mem_nhds hz)
    exact hf.comp ((differentiableOn_const z0).prodMk differentiableOn_id) fun z hz => hz

/-- **[TODO L5]** `∂f/∂w` of an analytic function on `ℂ²` is analytic.
    Hint: `AnalyticOnNhd.fderiv`, and
    `deriv (fun w => f (z, w)) w = fderiv ℂ f (z, w) (0, 1)` by the chain rule. -/
lemma analyticOnNhd_deriv_snd {f : ℂ × ℂ → ℂ} {s : Set (ℂ × ℂ)} (hs : IsOpen s)
    (hf : AnalyticOnNhd ℂ f s) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deriv (fun w => f (p.1, w)) p.2) s := by
  sorry

/-- Joint continuity of a Weierstrass polynomial. -/
lemma WPoly.continuousOn_eval {d : ℕ} {r : ℝ} (P : WPoly d r) :
    ContinuousOn (fun p : ℂ × ℂ => P.eval p.1 p.2) (ball (0 : ℂ) r ×ˢ univ) := by
  unfold WPoly.eval
  refine (continuous_snd.pow d).continuousOn.add (continuousOn_finsetSum _ fun k _ => ?_)
  exact ((P.coeff_hol k).continuousOn.comp continuousOn_fst fun p hp => hp.1).mul
    (continuous_snd.pow _).continuousOn

/-! ### §5.4  Algebra: Newton's identities -/

/-- **[TODO L3]** Coefficients of `∏ (X - a)` are universal polynomials in the
    power sums `p_1, …, p_d`.  Hint: `MvPolynomial.mul_esymm_eq_sum`
    (NewtonIdentities.lean) and `Multiset.prod_X_sub_C_coeff`; in
    characteristic 0 solve `k e_k = ∑ (-1)^(i-1) e_(k-i) p_i` recursively. -/
lemma exists_newton_coeff (d : ℕ) :
    ∃ Φ : Fin d → MvPolynomial (Fin d) ℂ, ∀ m : Multiset ℂ, Multiset.card m = d →
      ∀ k : Fin d, ((m.map fun a => Polynomial.X - Polynomial.C a).prod).coeff k =
        MvPolynomial.eval (fun j : Fin d => (m.map fun a => a ^ ((j : ℕ) + 1)).sum) (Φ k) := by
  sorry

/-- **[TODO L3']** A polynomial expression in holomorphic functions is holomorphic.
    Hint: `MvPolynomial.induction_on`. -/
lemma differentiableOn_mvPolynomial_eval {n : ℕ} (Φ : MvPolynomial (Fin n) ℂ)
    {q : Fin n → ℂ → ℂ} {U : Set ℂ} (hq : ∀ j, DifferentiableOn ℂ (q j) U) :
    DifferentiableOn ℂ (fun z => MvPolynomial.eval (fun j => q j z) Φ) U := by
  sorry

/-- **[TODO L7]** `∏ (w - a)` written with the coefficients of `∏ (X - a)`.
    Hint: `Polynomial.Monic.as_sum`, `natDegree_multiset_prod_X_sub_C_eq_card`,
    `Polynomial.eval_multiset_prod`, `Fin.sum_univ_eq_sum_range`. -/
lemma multiset_prod_sub_eq {d : ℕ} (m : Multiset ℂ) (hm : Multiset.card m = d) (w : ℂ) :
    (m.map fun a => w - a).prod =
      w ^ d + ∑ k : Fin d,
        ((m.map fun a => Polynomial.X - Polynomial.C a).prod).coeff k * w ^ (k : ℕ) := by
  sorry

/-! ### §5.5  Main theorem -/

/-- `f` is regular of order `d` in the `w`-direction. -/
def IsRegularOrder (f : ℂ × ℂ → ℂ) (d : ℕ) : Prop :=
  analyticOrderAt (fun w => f (0, w)) 0 = d

theorem weierstrass_preparation
    {f : ℂ × ℂ → ℂ}
    {d : ℕ}
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hf : DifferentiableOn ℂ f (Polydisc R S))
    (hreg : IsRegularOrder f d) :
    ∃ (r' s' : ℝ), 0 < r' ∧ 0 < s' ∧
    ∃ (P : WPoly d r') (u : ℂ × ℂ → ℂ),
      DifferentiableOn ℂ u (Polydisc r' s') ∧
      (∀ p ∈ Polydisc r' s', u p ≠ 0) ∧
      (∀ z' ∈ ball (0 : ℂ) r', ∀ w ∈ sphere (0 : ℂ) s', f (z', w) ≠ 0) ∧
      ∀ p ∈ Polydisc r' s',
        f p = u p * P.eval p.1 p.2 := by
  classical
  -- STEP A: the slice `w ↦ f(0,w)` is holomorphic and not locally zero
  have hg_hol : DifferentiableOn ℂ (fun w => f (0, w)) (ball (0 : ℂ) S) :=
    hf.comp (DifferentiableOn.prodMk (differentiableOn_const _) differentiableOn_id)
      (fun w hw => ⟨mem_ball_self hR, hw⟩)
  have hreg' : analyticOrderAt (fun w => f (0, w)) 0 = d := hreg
  have hg_ne_zero : ¬ ∀ᶠ w in 𝓝 0, f (0, w) = 0 := by
    rw [← analyticOrderAt_eq_top, hreg']; exact ENat.coe_ne_top d
  -- STEP B: radius `s'` with `0` the only zero of `f(0,·)` in `closedBall(0,s')`
  obtain ⟨s', ⟨hs'_pos, hs'_lt⟩, hB⟩ := isolated_zero_punctured_disc hS hg_hol hg_ne_zero
  have hf0_nonvan : ∀ w ∈ sphere (0 : ℂ) s', f (0, w) ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ = s' := mem_sphere_zero_iff_norm.mp hw
    refine hB w ?_ hw'.le
    rintro rfl
    simp at hw'
    linarith
  -- STEP C: radius `r'` keeping the circle free of zeros
  obtain ⟨r', hr'_pos, hr'R, hf_nonvan⟩ :=
    slice_nonvanish_near_zero hs'_pos hs'_lt hR hf.continuousOn hf0_nonvan
  have hsub2 : ball (0 : ℂ) r' ×ˢ sphere (0 : ℂ) s' ⊆ Polydisc R S := fun q hq =>
    ⟨ball_subset_ball hr'R hq.1,
      (sphere_subset_closedBall.trans (closedBall_subset_ball hs'_lt)) hq.2⟩
  have hfa : AnalyticOnNhd ℂ f (Polydisc R S) :=
    analyticOnNhd_of_differentiableOn_prod (isOpen_polydisc R S) hf
  have hslice : ∀ z' ∈ ball (0 : ℂ) r',
      DifferentiableOn ℂ (fun w => f (z', w)) (ball (0 : ℂ) S) := fun z' hz' =>
    hf.comp ((differentiableOn_const _).prodMk differentiableOn_id)
      fun w hw => ⟨ball_subset_ball hr'R hz', hw⟩
  -- STEP D: fibrewise zero factorisation
  have hfac : ∀ z' ∈ ball (0 : ℂ) r', ∃ (m : Multiset ℂ) (h : ℂ → ℂ),
      ZeroFactorization (fun w => f (z', w)) s' S m h := fun z' hz' =>
    exists_zero_factorization hs'_pos hs'_lt (hslice z' hz') (hf_nonvan z' hz')
  choose! m h hF using hfac
  have hprod_ne : ∀ z' ∈ ball (0 : ℂ) r', ∀ ζ ∈ sphere (0 : ℂ) s',
      ((m z').map fun a => ζ - a).prod ≠ 0 := by
    intro z' hz' ζ hζ h0
    obtain ⟨a, ha, hza⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
    have h1 : ‖a‖ < s' := mem_ball_zero_iff.mp ((hF z' hz').mem_ball a ha)
    have h2 : ‖ζ‖ = s' := mem_sphere_zero_iff_norm.mp hζ
    rw [sub_eq_zero] at hza
    rw [hza] at h2
    linarith
  -- STEP E: power sums
  obtain ⟨p, hp_def⟩ : ∃ p : ℕ → ℂ → ℂ, ∀ j z', p j z' = (2 * Real.pi * I : ℂ)⁻¹ *
      ∮ w in C(0, s'), w ^ j * (deriv (fun w => f (z', w)) w / f (z', w)) :=
    ⟨_, fun _ _ => rfl⟩
  have hp_eq : ∀ j, ∀ z' ∈ ball (0 : ℂ) r', p j z' = ((m z').map fun a => a ^ j).sum := by
    intro j z' hz'
    rw [hp_def, (hF z' hz').moment hs'_pos hs'_lt j, ← mul_assoc,
      inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]
  have hfd := analyticOnNhd_deriv_snd (isOpen_polydisc R S) hfa
  have hp_hol : ∀ j, DifferentiableOn ℂ (p j) (ball (0 : ℂ) r') := by
    intro j
    have key : DifferentiableOn ℂ (fun z' => ∮ w in C(0, s'),
        w ^ j * (deriv (fun w => f (z', w)) w / f (z', w))) (ball (0 : ℂ) r') := by
      refine differentiableOn_circleIntegral_param isOpen_ball hs'_pos ?_ ?_
      · exact (continuous_snd.pow j).continuousOn.mul
          ((hfd.continuousOn.mono hsub2).div (hf.continuousOn.mono hsub2)
            fun q hq => hf_nonvan q.1 hq.1 q.2 hq.2)
      · intro w hw
        have hd1 : DifferentiableOn ℂ (fun z => deriv (fun v => f (z, v)) w)
            (ball (0 : ℂ) r') :=
          hfd.differentiableOn.comp (differentiableOn_id.prodMk (differentiableOn_const w))
            fun z hz => hsub2 ⟨hz, hw⟩
        have hd2 : DifferentiableOn ℂ (fun z => f (z, w)) (ball (0 : ℂ) r') :=
          hf.comp (differentiableOn_id.prodMk (differentiableOn_const w))
            fun z hz => hsub2 ⟨hz, hw⟩
        exact (hd1.div hd2 fun z hz => hf_nonvan z hz w hw).const_mul (w ^ j)
    have hpj : p j = fun z' => (2 * Real.pi * I : ℂ)⁻¹ * ∮ w in C(0, s'),
        w ^ j * (deriv (fun w => f (z', w)) w / f (z', w)) := funext fun z' => hp_def j z'
    rw [hpj]
    exact key.const_mul _
  -- the zeros of `f(0,·)` in the disc: only `0`, with multiplicity `d`
  have hF0 := hF 0 (mem_ball_self hr'_pos)
  have hall : ∀ a ∈ m 0, a = 0 := by
    intro a ha
    by_contra hne
    have ha_ball := hF0.mem_ball a ha
    have e : f (0, a) = ((m 0).map fun b => a - b).prod * h 0 a :=
      hF0.eq a (ball_subset_ball hs'_lt.le ha_ball)
    have hz : f (0, a) = 0 := by
      rw [e, Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ha, sub_self a⟩), zero_mul]
    exact hB a hne (mem_ball_zero_iff.mp ha_ball).le hz
  have hcard0 : Multiset.card (m 0) = d := by
    have hord : analyticOrderAt (fun w => f (0, w)) 0 = (m 0).count 0 :=
      hF0.analyticOrderAt_eq hs'_lt (mem_ball_self hs'_pos)
    have hcount : (m 0).count 0 = d := by
      have := hord.symm.trans hreg'
      exact_mod_cast this
    rw [← hcount, Multiset.count_eq_card.mpr fun x hx => (hall x hx).symm]
  -- the number of zeros is locally constant, hence `d` everywhere
  have hcard : ∀ z' ∈ ball (0 : ℂ) r', Multiset.card (m z') = d := by
    have hcont0 : ContinuousOn (fun z => ((Multiset.card (m z) : ℕ) : ℂ)) (ball (0 : ℂ) r') :=
      (hp_hol 0).continuousOn.congr fun z hz => by rw [hp_eq 0 z hz]; simp
    intro z' hz'
    exact (natCast_eq_of_continuousOn (convex_ball (0 : ℂ) r').isPreconnected hcont0 hz'
      (mem_ball_self hr'_pos)).trans hcard0
  -- STEP F: coefficients via Newton's identities
  obtain ⟨Φ, hΦ⟩ := exists_newton_coeff d
  obtain ⟨c, hc_def⟩ : ∃ c : Fin d → ℂ → ℂ, ∀ k z',
      c k z' = MvPolynomial.eval (fun j : Fin d => p ((j : ℕ) + 1) z') (Φ k) :=
    ⟨_, fun _ _ => rfl⟩
  have hc_hol : ∀ k, DifferentiableOn ℂ (c k) (ball (0 : ℂ) r') := fun k =>
    (differentiableOn_mvPolynomial_eval (Φ k) fun j => hp_hol _).congr
      fun z _ => hc_def k z
  have hc_eq : ∀ z' ∈ ball (0 : ℂ) r', ∀ k : Fin d,
      c k z' = ((m z').map fun a => Polynomial.X - Polynomial.C a).prod.coeff k := by
    intro z' hz' k
    rw [hc_def, hΦ (m z') (hcard z' hz') k]
    congr 1
    funext j
    exact hp_eq _ z' hz'
  have hc_zero : ∀ k, c k 0 = 0 := by
    intro k
    have hm0 : m 0 = Multiset.replicate d 0 := Multiset.eq_replicate.mpr ⟨hcard0, hall⟩
    rw [hc_eq 0 (mem_ball_self hr'_pos) k, hm0]
    simp [Polynomial.coeff_X_pow, k.isLt.ne]
  let P : WPoly d r' := ⟨c, hc_hol, hc_zero⟩
  have hPeval : ∀ z' w, P.eval z' w = w ^ d + ∑ k : Fin d, c k z' * w ^ (k : ℕ) :=
    fun _ _ => rfl
  have hPprod : ∀ z' ∈ ball (0 : ℂ) r', ∀ w,
      P.eval z' w = ((m z').map fun a => w - a).prod := by
    intro z' hz' w
    rw [hPeval, multiset_prod_sub_eq (m z') (hcard z' hz') w]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hc_eq z' hz' k]
  have hP_ne : ∀ z' ∈ ball (0 : ℂ) r', ∀ ζ ∈ sphere (0 : ℂ) s', P.eval z' ζ ≠ 0 :=
    fun z' hz' ζ hζ => by rw [hPprod z' hz' ζ]; exact hprod_ne z' hz' ζ hζ
  -- STEP G: the unit, as a Cauchy integral
  obtain ⟨u, hu_def⟩ : ∃ u : ℂ × ℂ → ℂ, ∀ q, u q = (2 * Real.pi * I : ℂ)⁻¹ •
      ∮ ζ in C(0, s'), (ζ - q.2)⁻¹ • (f (q.1, ζ) / P.eval q.1 ζ) :=
    ⟨_, fun _ => rfl⟩
  have hu_fib : ∀ z' ∈ ball (0 : ℂ) r', ∀ w ∈ ball (0 : ℂ) s', u (z', w) = h z' w := by
    intro z' hz' w hw
    have hFz := hF z' hz'
    have hcongr : EqOn (fun ζ => (ζ - w)⁻¹ • (f (z', ζ) / P.eval z' ζ))
        (fun ζ => (ζ - w)⁻¹ • h z' ζ) (sphere (0 : ℂ) s') := by
      intro ζ hζ
      have hζS : ζ ∈ ball (0 : ℂ) S :=
        (sphere_subset_closedBall.trans (closedBall_subset_ball hs'_lt)) hζ
      have e : f (z', ζ) = ((m z').map fun a => ζ - a).prod * h z' ζ := hFz.eq ζ hζS
      show (ζ - w)⁻¹ • (f (z', ζ) / P.eval z' ζ) = (ζ - w)⁻¹ • h z' ζ
      rw [hPprod z' hz' ζ, e, mul_div_cancel_left₀ _ (hprod_ne z' hz' ζ hζ)]
    have hhd : DifferentiableOn ℂ (h z') (closedBall (0 : ℂ) s') :=
      hFz.hol.mono (closedBall_subset_ball hs'_lt)
    rw [hu_def]
    show (2 * Real.pi * I : ℂ)⁻¹ •
        (∮ ζ in C(0, s'), (ζ - w)⁻¹ • (f (z', ζ) / P.eval z' ζ)) = h z' w
    rw [circleIntegral.integral_congr hs'_pos.le hcongr, hhd.circleIntegral_sub_inv_smul hw,
      inv_smul_smul₀ two_pi_I_ne_zero]
  have hu_fun : u = fun q => (2 * Real.pi * I : ℂ)⁻¹ •
      ∮ ζ in C(0, s'), (ζ - q.2)⁻¹ • (f (q.1, ζ) / P.eval q.1 ζ) := funext hu_def
  refine ⟨r', s', hr'_pos, hs'_pos, P, u, ?_, ?_, hf_nonvan, ?_⟩
  · -- holomorphy of `u`: continuous + separately analytic ⟹ analytic (Osgood)
    refine (osgood (isOpen_polydisc r' s') ?_ ?_ ?_).differentiableOn
    · -- joint continuity
      have hc1 : Continuous fun x : (ℂ × ℂ) × ℂ => (x.1.1, x.2) := by fun_prop
      have hcontF : ContinuousOn
          (fun x : (ℂ × ℂ) × ℂ => (x.2 - x.1.2)⁻¹ • (f (x.1.1, x.2) / P.eval x.1.1 x.2))
          (Polydisc r' s' ×ˢ sphere (0 : ℂ) s') := by
        refine (((by fun_prop : Continuous fun x : (ℂ × ℂ) × ℂ => x.2 - x.1.2).continuousOn
          ).inv₀ ?_).smul ((hf.continuousOn.comp hc1.continuousOn
            fun x hx => hsub2 ⟨hx.1.1, hx.2⟩).div
          (P.continuousOn_eval.comp hc1.continuousOn fun x hx => ⟨hx.1.1, trivial⟩) ?_)
        · intro x hx h0
          have h1 : ‖x.1.2‖ < s' := mem_ball_zero_iff.mp hx.1.2
          have h2 : ‖x.2‖ = s' := mem_sphere_zero_iff_norm.mp hx.2
          rw [sub_eq_zero] at h0
          rw [h0] at h2
          linarith
        · intro x hx
          exact hP_ne x.1.1 hx.1.1 x.2 hx.2
      rw [hu_fun]
      exact (continuousOn_circleIntegral_param hs'_pos.le hcontF).const_smul _
    · -- analytic in `z'`
      intro z0 z1 hz
      obtain ⟨hz0, hz1⟩ := mem_polydisc'.mp hz
      have hdiff : DifferentiableOn ℂ (fun z => u (z, z1)) (ball (0 : ℂ) r') := by
        have hfun : (fun z => u (z, z1)) = fun z => (2 * Real.pi * I : ℂ)⁻¹ •
            ∮ ζ in C(0, s'), (ζ - z1)⁻¹ • (f (z, ζ) / P.eval z ζ) :=
          funext fun z => hu_def (z, z1)
        rw [hfun]
        refine (differentiableOn_circleIntegral_param isOpen_ball hs'_pos ?_ ?_).const_smul _
        · refine (((by fun_prop : Continuous fun x : ℂ × ℂ => x.2 - z1).continuousOn
            ).inv₀ ?_).smul ((hf.continuousOn.mono hsub2).div
              (P.continuousOn_eval.mono fun x hx => ⟨hx.1, trivial⟩) ?_)
          · intro x hx h0
            have h1 : ‖z1‖ < s' := mem_ball_zero_iff.mp hz1
            have h2 : ‖x.2‖ = s' := mem_sphere_zero_iff_norm.mp hx.2
            rw [sub_eq_zero] at h0
            rw [h0] at h2
            linarith
          · intro x hx
            exact hP_ne x.1 hx.1 x.2 hx.2
        · intro ζ hζ
          have hd2 : DifferentiableOn ℂ (fun z => f (z, ζ)) (ball (0 : ℂ) r') :=
            hf.comp (differentiableOn_id.prodMk (differentiableOn_const ζ))
              fun z hz => hsub2 ⟨hz, hζ⟩
          exact (hd2.div (P.eval_differentiableOn_fst ζ)
            fun z hz => hP_ne z hz ζ hζ).const_smul _
      exact hdiff.analyticAt (isOpen_ball.mem_nhds hz0)
    · -- analytic in `w`: equals `h z0` near `z1`
      intro z0 z1 hz
      obtain ⟨hz0, hz1⟩ := mem_polydisc'.mp hz
      have hh : AnalyticAt ℂ (h z0) z1 :=
        (hF z0 hz0).hol.analyticAt (isOpen_ball.mem_nhds (ball_subset_ball hs'_lt.le hz1))
      exact hh.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz1)
        fun w hw => (hu_fib z0 hz0 w hw).symm)
  · -- `u` does not vanish
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_polydisc'.mp hq
    have hu' : u q = h q.1 q.2 := hu_fib q.1 hq1 q.2 hq2
    rw [hu']
    exact (hF q.1 hq1).ne_zero q.2 (ball_subset_closedBall hq2)
  · -- the factorisation
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_polydisc'.mp hq
    have e : f (q.1, q.2) = ((m q.1).map fun a => q.2 - a).prod * h q.1 q.2 :=
      (hF q.1 hq1).eq q.2 (ball_subset_ball hs'_lt.le hq2)
    have hu' : u (q.1, q.2) = h q.1 q.2 := hu_fib q.1 hq1 q.2 hq2
    show f (q.1, q.2) = u (q.1, q.2) * P.eval q.1 q.2
    rw [e, hu', hPprod q.1 hq1 q.2, mul_comm]

/-
============================================================
§6  UNIQUENESS
============================================================

From u*P = v*P with u,v holomorphic units, conclude u = v.
-/
lemma unit_eq_of_wpoly_eq
    {d : ℕ} {r' s' : ℝ} (hs' : 0 < s') (_hr' : 0 < r')
    {P : WPoly d r'} {u v : ℂ × ℂ → ℂ}
    (hu_hol : DifferentiableOn ℂ u (Polydisc r' s'))
    (hv_hol : DifferentiableOn ℂ v (Polydisc r' s'))
    (hfact : ∀ p ∈ Polydisc r' s', u p * P.eval p.1 p.2 = v p * P.eval p.1 p.2) :
    ∀ p ∈ Polydisc r' s', u p = v p := by
  -- For fixed z' ∈ ball(0,r'):
  -- - P(z',·) is a monic polynomial of degree d in w (it's w^d + lower order terms)
  -- - So P(z',w) = 0 for at most d values of w
  have hP_nonzero : ∀ z' ∈ ball (0 : ℂ) r', ¬ ∀ w ∈ ball (0 : ℂ) s', P.eval z' w = 0 := by
    intro z' hz' hP_zero
    have hP_poly : ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ w, P.eval z' w = p.eval w :=
      ⟨P.toPoly z', (P.toPoly_monic z').ne_zero, fun w => (P.eval_toPoly z' w).symm⟩
    obtain ⟨p, hp_ne_zero, hp_eval⟩ := hP_poly
    have hP_inf_roots : Set.Infinite {w : ℂ | p.eval w = 0} := by
      have hP_poly_zero : Set.Infinite (ball (0 : ℂ) s') := by
        have hP_poly_roots : Set.Infinite (Set.image (fun x : ℝ => x : ℝ → ℂ) (Set.Ioo 0 s')) := by
          exact Set.Infinite.image ( fun x => by aesop ) ( Set.Ioo_infinite hs' );
        exact hP_poly_roots.mono fun x hx => by rcases hx with ⟨ x, hx, rfl ⟩ ; simpa [ abs_of_pos hx.1 ] using hx.2;
      exact hP_poly_zero.mono fun w hw => by simpa [ hp_eval ] using hP_zero w hw;
    have hP_contradiction : p = 0 := by
      exact Classical.not_not.1 fun h => hP_inf_roots <| p.roots.toFinset.finite_toSet.subset fun x hx => by aesop;
    exact hp_ne_zero hP_contradiction;
  -- Fix an arbitrary $z' \in \text{ball}(0, r')$.
  have h_fixed_z' : ∀ z' ∈ ball (0 : ℂ) r', ∀ w ∈ ball (0 : ℂ) s', u (z', w) = v (z', w) := by
    intro z' hz' w hw
    have hP_nonzero_z' : ¬ ∀ w ∈ ball (0 : ℂ) s', P.eval z' w = 0 := hP_nonzero z' hz'
    have h_eq : ∀ w ∈ ball (0 : ℂ) s', u (z', w) * P.eval z' w = v (z', w) * P.eval z' w := by
      exact fun w hw => hfact ( z', w ) ⟨ hz', hw ⟩
    have h_eq_all : ∀ w ∈ ball (0 : ℂ) s', u (z', w) = v (z', w) := by
      have h_eq_all : AnalyticOnNhd ℂ (fun w => u (z', w) - v (z', w)) (ball (0 : ℂ) s') := by
        apply_rules [ DifferentiableOn.analyticOnNhd, hu_hol.comp, hv_hol.comp ];
        · exact DifferentiableOn.sub ( hu_hol.comp ( differentiableOn_const _ |> DifferentiableOn.prodMk <| differentiableOn_id ) fun x hx => ⟨ hz', hx ⟩ ) ( hv_hol.comp ( differentiableOn_const _ |> DifferentiableOn.prodMk <| differentiableOn_id ) fun x hx => ⟨ hz', hx ⟩ );
        · exact Metric.isOpen_ball;
      have h_eq_all : ∀ w ∈ ball (0 : ℂ) s', u (z', w) - v (z', w) = 0 := by
        intro w hw
        have h_acc : ∃ w₀ ∈ ball (0 : ℂ) s', P.eval z' w₀ ≠ 0 ∧ ∀ᶠ w in nhds w₀, P.eval z' w ≠ 0 := by
          have h_cont : ContinuousOn (fun w => P.eval z' w) (ball (0 : ℂ) s') := by
            exact Continuous.continuousOn ( by unfold WPoly.eval; continuity );
          obtain ⟨w₀, hw₀⟩ : ∃ w₀ ∈ ball (0 : ℂ) s', P.eval z' w₀ ≠ 0 := by
            exact by push_neg at hP_nonzero_z'; exact hP_nonzero_z';
          exact ⟨ w₀, hw₀.1, hw₀.2, h_cont.continuousAt ( IsOpen.mem_nhds Metric.isOpen_ball hw₀.1 ) |> fun h => h.eventually_ne hw₀.2 ⟩
        obtain ⟨ w₀, hw₀₁, hw₀₂, hw₀₃ ⟩ := h_acc; have := h_eq_all.eqOn_zero_of_preconnected_of_eventuallyEq_zero ( show IsPreconnected ( ball 0 s' ) from convex_ball _ _ |> Convex.isPreconnected ) hw₀₁; simp_all +decide [ sub_eq_iff_eq_add ] ;
        exact sub_eq_zero.mp ( this ( by filter_upwards [ hw₀₃, IsOpen.mem_nhds ( isOpen_lt continuous_norm continuous_const ) hw₀₁ ] with w hw₁ hw₂ using sub_eq_zero.mpr <| Or.resolve_right ( h_eq w hw₂ ) hw₁ ) <| by simpa using hw ) ▸ rfl;
      exact fun w hw => sub_eq_zero.mp ( h_eq_all w hw )
    exact h_eq_all w hw;
  exact fun p hp => h_fixed_z' p.1 hp.1 p.2 hp.2

/-- Uniqueness of the Weierstrass factorisation.
    Given f = u·P = v·Q on a polydisc with u, v units and
    f nonvanishing on the shell, P = Q and u = v. -/
theorem weierstrass_unique
    {f : ℂ × ℂ → ℂ}
    {d : ℕ} {r' s' : ℝ}
    (hs' : 0 < s') (hr' : 0 < r')
    {P Q : WPoly d r'}
    {u v : ℂ × ℂ → ℂ}
    (hu_hol : DifferentiableOn ℂ u (Polydisc r' s'))
    (hv_hol : DifferentiableOn ℂ v (Polydisc r' s'))
    (hPfact : ∀ p ∈ Polydisc r' s', f p = u p * P.eval p.1 p.2)
    (hQfact : ∀ p ∈ Polydisc r' s', f p = v p * Q.eval p.1 p.2)
    (hu_unit : ∀ p ∈ Polydisc r' s', u p ≠ 0)
    (hv_unit : ∀ p ∈ Polydisc r' s', v p ≠ 0)
    -- f is nonvanishing on the shell (from the existence proof)
    (_hf_shell : ∀ z' ∈ ball (0 : ℂ) r', ∀ w ∈ sphere (0 : ℂ) s', f (z', w) ≠ 0) :
    (∀ z' ∈ ball (0 : ℂ) r', ∀ w, P.eval z' w = Q.eval z' w) ∧
    (∀ p ∈ Polydisc r' s', u p = v p) := by
  -- u*P = v*Q on the polydisc
  have hUPVQ : ∀ p ∈ Polydisc r' s',
      u p * P.eval p.1 p.2 = v p * Q.eval p.1 p.2 := by
    intro p hp; rw [← hPfact p hp, ← hQfact p hp]
  -- Part 1: P = Q (using the shell condition to count roots)
  have hPQ : ∀ z' ∈ ball (0 : ℂ) r', ∀ w, P.eval z' w = Q.eval z' w := by
    intro z' hz' w
    -- Show P = Q on ball(0, s'), then extend by polynomial identity
    suffices h : ∀ w ∈ ball (0 : ℂ) s', P.eval z' w = Q.eval z' w by
      have hvan : ∀ w ∈ ball (0 : ℂ) s', ∑ k : Fin d,
          (P.coeff k z' - Q.coeff k z') * w ^ (k : ℕ) = 0 := by
        intro w hw; rw [← WPoly.eval_sub]; exact sub_eq_zero.mpr (h w hw)
      have hall := poly_sum_vanish_everywhere hs' hvan w
      have hsub := WPoly.eval_sub P Q z' w
      rw [hall] at hsub; exact sub_eq_zero.mp hsub
    exact wpoly_diff_zero_of_unit_eq hs' hr' hu_hol hv_hol hUPVQ hu_unit hv_unit z' hz'
  constructor
  · exact hPQ
  · -- Part 2: u = v, using P = Q
    have hfact' : ∀ p ∈ Polydisc r' s',
        u p * P.eval p.1 p.2 = v p * P.eval p.1 p.2 := by
      intro p hp
      have := hUPVQ p hp
      have hp1 : p.1 ∈ ball (0 : ℂ) r' := hp.1
      rw [← hPQ p.1 hp1 p.2] at this
      exact this
    exact unit_eq_of_wpoly_eq hs' hr' hu_hol hv_hol hfact'

end