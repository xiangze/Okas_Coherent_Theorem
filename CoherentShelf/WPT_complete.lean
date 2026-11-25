import Mathlib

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
      rw [analyticOrderAt_mul (hh.analyticAt hUa) (q.differentiable.analyticAt a),
        analyticOrderAt_eq_zero.mpr (Or.inr (hh0 a ha)), zero_add,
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
-- dsimp only
--    rw [WPoly.eval_toPoly, WPoly.eval_toPoly, div_mul_eq_mul_div, eq_div_iff (hu0 w hw)]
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
-- §5  MAIN THEOREM STATEMENT
-- ============================================================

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
  -- STEP A: The slice g := w ↦ f(0,w) is analytic and has isolated zeros
  have hg_hol : DifferentiableOn ℂ (fun w => f (0, w)) (ball (0 : ℂ) S) := by
    exact hf.comp (DifferentiableOn.prodMk (differentiableOn_const _) differentiableOn_id)
      (fun w hw => ⟨mem_ball_self hR, hw⟩)
  have hg_ne_zero : ¬ ∀ᶠ w in nhds 0, f (0, w) = 0 := by
    rw [← analyticOrderAt_eq_top]; rw [hreg]; exact ENat.coe_ne_top d
  -- STEP B: Pick s' so that f(0, w) ≠ 0 on |w| = s'
  obtain ⟨s', ⟨hs'_pos, hs'_lt⟩, hf0_nonvan⟩ :=
    isolated_zero_gives_avoiding_circle hS hg_hol hg_ne_zero
  -- STEP C: Find r' so that f(z', w) ≠ 0 on |z'|<r', |w|=s'
  obtain ⟨r', hr'_pos, _, hf_nonvan⟩ :=
    slice_nonvanish_near_zero hs'_pos hs'_lt hR hf.continuousOn hf0_nonvan
  -- STEP D-F: Construct P, u, verify factorisation
  -- This requires the argument principle and Newton's identities.
  sorry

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
