
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.Ring.Basic

open TopologicalSpace TopCat CategoryTheory Opposite
open scoped Manifold

-- Fix a complex manifold M throughout.
-- E : the model normed space (e.g. Fin n → ℂ)
-- H : the charted space model (often = E for boundaryless manifolds)
-- I : ModelWithCorners ℂ E H
-- M : the manifold itself

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]  -- C¹ is enough; holomorphic implies smooth

-- The carrier as a TopCat object
noncomputable def complexManifoldTop : TopCat := TopCat.of M

-- Holomorphic sections on an open U ⊆ M are functions f : M → ℂ
-- that are complex-differentiable on U.
-- The model for the target is 𝓘(ℂ, ℂ) — the standard complex model.
def HolomorphicOn (U : Opens M) : Type :=
  { f : M → ℂ // MDifferentiableOn I 𝓘(ℂ, ℂ) f U }

  noncomputable instance (U : Opens M) : CommRing (HolomorphicOn U) where
  zero := ⟨fun _ => 0, mdifferentiableOn_const⟩
  one  := ⟨fun _ => 1, mdifferentiableOn_const⟩
  add  := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨fun x => f x + g x, hf.add hg⟩
  mul  := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨fun x => f x * g x, hf.mul hg⟩
  neg  := fun ⟨f, hf⟩ => ⟨fun x => -f x, hf.neg⟩
  -- ring axioms: inherited pointwise from ℂ
  add_assoc      := fun _ _ _ => Subtype.ext (funext fun x => add_assoc _ _ _)
  add_comm       := fun _ _   => Subtype.ext (funext fun x => add_comm _ _)
  zero_add       := fun _     => Subtype.ext (funext fun x => zero_add _)
  add_zero       := fun _     => Subtype.ext (funext fun x => add_zero _)
  add_left_neg   := fun _     => Subtype.ext (funext fun x => add_left_neg _)
  mul_assoc      := fun _ _ _ => Subtype.ext (funext fun x => mul_assoc _ _ _)
  mul_comm       := fun _ _   => Subtype.ext (funext fun x => mul_comm _ _)
  one_mul        := fun _     => Subtype.ext (funext fun x => one_mul _)
  mul_one        := fun _     => Subtype.ext (funext fun x => mul_one _)
  left_distrib   := fun _ _ _ => Subtype.ext (funext fun x => left_distrib _ _ _)
  right_distrib  := fun _ _ _ => Subtype.ext (funext fun x => right_distrib _ _ _)

--- Step 5: The presheaf functor
noncomputable def holomorphicPresheaf :
    TopCat.Presheaf CommRingCat (TopCat.of M) where

  -- Object map: open U ↦ ring of holomorphic functions on U
  obj U :=
    CommRingCat.of (HolomorphicOn (X := M) (Opposite.unop U))

  -- Morphism map: inclusions V ≤ U  ↦  restriction f ↦ f|_V
  map {U V} i :=
    CommRingCat.ofHom {
      toFun := fun ⟨f, hf⟩ =>
        ⟨f, hf.mono (Opens.le_def.mp (leOfHom i.unop))⟩
      map_zero' := rfl
      map_one'  := rfl
      map_add'  := fun _ _ => rfl
      map_mul'  := fun _ _ => rfl
    }
  -- Functoriality: trivially satisfied since restriction is just coercion
  map_id _   := CommRingCat.hom_ext (fun _ => rfl)
  map_comp _ _ := CommRingCat.hom_ext (fun _ => rfl)

--
theorem holomorphicPresheaf_isSheaf :
    (holomorphicPresheaf (I := I) (M := M)).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  -- The gluing is the pointwise function defined on ⋃ᵢ Uᵢ
  refine ⟨⟨fun x => (sf (hx.choose) ⟨x, hx.choose_spec.2⟩).val, ?_⟩,
          ?_, ?_⟩
  · -- Holomorphicity: local condition, holds on each Uᵢ
    apply MDifferentiableOn.congr_of_forall_mem
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    -- On Uᵢ, the function agrees with sf i which is MDifferentiableOn
    exact (sf i).prop.mono (Opens.subset_iSup U i) hi
  · -- Restriction property: gluing restricts to sf i on each Uᵢ
    intro i
    ext ⟨x, hx⟩
    -- Use compatibility: all sf i agree on overlaps
    simp [hcompat]
  · -- Uniqueness: two gluings agreeing on all Uᵢ must agree everywhere
    intro t ht
    ext ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact congr_fun (congr_arg Subtype.val (ht i)) ⟨x, hi⟩


noncomputable def holomorphicSheaf :
    TopCat.Sheaf CommRingCat (TopCat.of M) :=
  ⟨holomorphicPresheaf, holomorphicPresheaf_isSheaf⟩

  #check MDifferentiableOn.mono
-- MDifferentiableOn I I' f s → t ⊆ s → MDifferentiableOn I I' f t

-- Not yet in Mathlib by this name, but provable from first principles:
-- If ∀ x ∈ U, ∃ i, x ∈ Uᵢ ∧ MDifferentiableOn I 𝓘(ℂ,ℂ) f Uᵢ
-- then MDifferentiableOn I 𝓘(ℂ,ℂ) f U
theorem MDifferentiableOn.of_locally
    (h : ∀ x ∈ U, ∃ V : Opens M, x ∈ V ∧
         MDifferentiableOn I 𝓘(ℂ, ℂ) f V) :
    MDifferentiableOn I 𝓘(ℂ, ℂ) f U := by
  intro x hx
  obtain ⟨V, hxV, hV⟩ := h x hx
  exact (hV x hxV).mono_of_mem (V.mem_nhdsWithin hxV)
