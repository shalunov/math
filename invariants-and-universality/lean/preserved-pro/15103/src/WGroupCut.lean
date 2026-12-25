import WBlocks
import IUPrintedBrunnianSupportExactStock

/-! Retraction onto the finitely many blocks needed by one prescribed element.
The kernel test takes place on words, using the published finite support theorem. -/
open Cardinal InvariantsUniversality.Deletion
open scoped Classical commutatorElement
universe u v
namespace Width

def GroupBase (Q : Type v) [Group Q] (I : Type u) : Prop :=
  (∀ a b c : Q, ⁅⁅a,b⁆,c⁆ = 1) ∧
  ∃ (J B : Type v) (g : J → Q) (b : J → B),
    Subgroup.closure (Set.range g) = ⊤ ∧
    (∀ i, ∃ d : Q →* Q, ∀ j, d (g j) = if b j = i then 1 else g j) ∧
    ∀ i, lift.{u} #{j | b j = i} < lift.{v} #I

namespace GroupBase
variable {Q B J : Type v} [Group Q] {g : J → Q} {b : J → B}

theorem drop_set (del : ∀ i, ∃ d : Q →* Q, ∀ j, d (g j) = if b j = i then 1 else g j)
    (T : Finset B) : ∃ d : Q →* Q, ∀ j, d (g j) = if b j ∈ T then 1 else g j := by
  induction T using Finset.induction_on with
  | empty => exact ⟨MonoidHom.id Q, fun j => by simp⟩
  | @insert i T _ ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, he⟩ := del i
    refine ⟨e.comp d, fun j => ?_⟩
    by_cases h : b j ∈ T <;> simp [hd, h, he]

theorem retain (gen : Subgroup.closure (Set.range g) = ⊤)
    (del : ∀ i, ∃ d : Q →* Q, ∀ j, d (g j) = if b j = i then 1 else g j)
    (T : Finset B) :
    ∃ f : Q →* Q, ∀ j, f (g j) = if b j ∈ T then g j else 1 := by
  let E : FreeGroup J →* Q := FreeGroup.lift g
  have onto : Function.Surjective E :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr gen
  let F : FreeGroup J →* Q := FreeGroup.lift (fun j => if b j ∈ T then g j else 1)
  have hk : E.ker ≤ F.ker := by
    intro x hx
    obtain ⟨S,hS⟩ := DeletableGenerators.word_support (G := Q) x
    obtain ⟨d,hd⟩ := drop_set del (S.image b \ T)
    have eq : F x = (d.comp E) x := by
      apply hS
      intro j hj
      simp only [F, E, FreeGroup.lift_apply_of, MonoidHom.comp_apply, hd,
        Finset.mem_sdiff, Finset.mem_image_of_mem b hj, true_and, ite_not]
    exact MonoidHom.mem_ker.mpr (eq.trans (by rw [MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hx, map_one]))
  let e := QuotientGroup.quotientKerEquivOfSurjective E onto
  let f := (QuotientGroup.lift E.ker F hk).comp e.symm.toMonoidHom
  refine ⟨f, fun j => ?_⟩
  have he : e (QuotientGroup.mk' E.ker (FreeGroup.of j)) = g j :=
    FreeGroup.lift_apply_of
  have ev (x : FreeGroup J) : f (e (QuotientGroup.mk' E.ker x)) = F x := by
    change QuotientGroup.lift E.ker F hk (e.symm (e _)) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [← he, ev, he]
  exact FreeGroup.lift_apply_of

theorem keep {I : Type u} [Infinite I] (D : GroupBase Q I) (w : Q) :
    ∃ (s : Set Q) (f : Q →* Q), lift.{u} #s < lift.{v} #I ∧ f w = w ∧
      ∀ x, f x ∈ Subgroup.closure s := by
  obtain ⟨_,J,B,g,b,gen,del,small⟩ := D
  let E : FreeGroup J →* Q := FreeGroup.lift g
  have onto : Function.Surjective E :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr gen
  obtain ⟨x,rfl⟩ := onto w
  obtain ⟨S,hS⟩ := DeletableGenerators.word_support (G := Q) x
  let T := S.image b
  obtain ⟨f,hf⟩ := retain gen del T
  let s := Set.range (fun j : {j | b j ∈ T} => g j)
  refine ⟨s,f,lt_of_le_of_lt (lift_le.mpr mk_range_le) (small_blocks small T),?_,?_⟩
  · change (f.comp E) x = E x
    apply hS
    intro j hj
    simp only [MonoidHom.comp_apply, E, FreeGroup.lift_apply_of, hf,
      ite_eq_left (show b j ∈ T from Finset.mem_image_of_mem b hj)]
  · intro y
    have hy : y ∈ Subgroup.closure (Set.range g) := gen.symm ▸ Subgroup.mem_top y
    refine Subgroup.closure_induction (p := fun z _ => f z ∈ Subgroup.closure s)
      ?_ (by simp) (fun _ _ _ _ h k => by rw [map_mul]; exact Subgroup.mul_mem _ h k)
      (fun _ _ h => by rw [map_inv]; exact Subgroup.inv_mem _ h) hy
    rintro _ ⟨j,rfl⟩
    rw [hf]
    split
    · next h => exact Subgroup.subset_closure (k := s) ⟨⟨j,h⟩,rfl⟩
    · exact Subgroup.one_mem _

end GroupBase
end Width
