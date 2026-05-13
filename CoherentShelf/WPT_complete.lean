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

/-- Key lemma for uniqueness: if `u·P = v·Q` on a polydisc with `u`, `v`
    nonvanishing holomorphic units, then `P = Q` on `ball(0,s')`.

    The standard proof uses either:
    1. The **argument principle** to show all `d` roots of `Q(z',·)` lie inside
       `ball(0,s')`, then the polynomial identity principle (a degree `< d`
       polynomial vanishing at `d` points is zero), or
    2. The **Weierstrass Division Theorem** (`f = q·P + r` uniquely with
       `deg_w(r) < d`), which implies `P = Q` by comparing two divisions.

    Both the argument principle and the Weierstrass Division Theorem are
    currently absent from Mathlib, so this lemma remains as `sorry`. -/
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
  sorry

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
    have hP_poly : ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ w, P.eval z' w = p.eval w := by
      refine' ⟨ Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C ( P.coeff k z' ) * Polynomial.X ^ ( k : ℕ ), _, _ ⟩ <;> simp_all +decide [ Polynomial.eval_finset_sum ];
      · refine' ne_of_apply_ne ( fun p => p.coeff d ) _ ; simp +decide [ Polynomial.coeff_eq_zero_of_natDegree_lt ];
      · grind +locals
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