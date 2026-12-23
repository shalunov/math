module
public import EvaluatorEquivalenceExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal MissingColors
noncomputable section

/-- Corollary 16.1.4, including exact family size and every larger square. -/
theorem evaluator_local_obstruction {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (hk : ((2 : Cardinal.{0}) ^ δ).IsSingular) :
    let θ := Order.succ (((2 : Cardinal.{0}) ^ δ).ord.cof)
    (∃ F : Set (Set (EvalIndex θ)), #F = θ ∧
      ¬∃ D : Set (Set (EvalIndex θ)), #D ≤ δ ∧ ∀ s ∈ F, Generated δ D s) ∧
    (∀ (Y : Type), θ ≤ #Y → ∃ S : Set (Y × Y), ¬ RectGenerated δ Y Y S) := by
  dsimp only
  let k : Cardinal.{0} := 2 ^ δ
  let θ := Order.succ k.ord.cof
  let X := EvalIndex θ
  change (∃ F : Set (Set X), #F = θ ∧
    ¬∃ D : Set (Set X), #D ≤ δ ∧ ∀ s ∈ F, Generated δ D s) ∧ _
  have hX : #X = θ := evalIndex_card θ
  have hδθ : δ ≤ θ := (Cardinal.lt_cof_ord_power hδ Cardinal.one_lt_two).le.trans (Order.le_succ _)
  have hθ : ℵ₀ ≤ θ := hδ.trans hδθ
  have hX' : k.ord.cof < #X := hX ▸ (Order.lt_succ _)
  obtain ⟨a⟩ := Cardinal.eq.mp ((evalCube_card δ).trans (label_card k).symm)
  obtain ⟨j⟩ := (Cardinal.le_def (EvalCode δ) (Label k)).mp
    ((evalCode_card_le hδ).trans_eq (label_card k).symm)
  let : Nonempty (EvalCode δ) := ⟨fun _ => ⟨∅,⟨0,.empty⟩⟩⟩
  let j' := Function.invFun j
  have hJ : Function.LeftInverse j' j := Function.leftInverse_invFun j.injective
  obtain ⟨G,hG⟩ := two_label_singular_omission hk hX' hX'
    (fun x y => a (evalSectionwise (j' x) (a.symm y)))
  let rows (xi : X × EvalIndex δ) : Set X := {y | (a.symm (G xi.1 y)) xi.2 = true}
  let F : Set (Set X) := range rows ∪ range (fun x : X => ({x} : Set X))
  have hrows : #(range rows) ≤ θ := by
    apply Cardinal.mk_range_le.trans
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hX, evalIndex_card]
    exact (mul_le_mul' le_rfl hδθ).trans_eq (Cardinal.mul_eq_self hθ)
  have hsing : #(range (fun x : X => ({x} : Set X))) = θ :=
    (Cardinal.mk_range_eq _ Set.singleton_injective).trans hX
  have hF : #F = θ := by
    apply le_antisymm
    · exact (Cardinal.mk_union_le _ _).trans
        ((add_le_add hrows hsing.le).trans_eq (Cardinal.add_eq_self hθ))
    · exact hsing.symm.le.trans (Cardinal.mk_le_mk_of_subset Set.subset_union_right)
  have hBad : ¬∃ D : Set (Set X), #D ≤ δ ∧ ∀ s ∈ F, Generated δ D s := by
    rintro ⟨D,hD,hh⟩
    obtain ⟨q,hq⟩ := small_dictionary_labels hD
    have read (x : X) (i : EvalIndex δ) : ∃ t, Generated δ (range evalBit) t ∧
        q ⁻¹' t = rows (x,i) := by
      refine lifted_generated q (fun s hs => ?_) (hh _ (Or.inl ⟨(x,i),rfl⟩))
      obtain ⟨l,hl⟩ := hq s hs
      exact ⟨evalBit l,⟨0,.basic ⟨l,rfl⟩⟩,hl⟩
    choose T hT hEq using read
    let p (x : X) (i : EvalIndex δ) : EvalBorel δ := ⟨T x i,hT x i⟩
    apply hG
    refine ⟨j ∘ p,a ∘ q,fun x y => ?_⟩
    change G x y = a (evalSectionwise (j' (j (p x))) (a.symm (a (q y))))
    rw [hJ,a.symm_apply_apply,← a.apply_symm_apply (G x y)]
    apply congrArg a
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [evalSectionwise_bit]
    change y ∈ rows (x,i) ↔ y ∈ q ⁻¹' T x i
    rw [hEq]
  refine ⟨⟨F,hF,hBad⟩,fun Y hY => ?_⟩
  obtain ⟨f⟩ := (Cardinal.le_def F X).mp (hF.trans_le hX.ge)
  let Inc : Set (X × X) := {z | ∃ s : F, f s = z.1 ∧ z.2 ∈ s.val}
  have hInc : ¬ RectGenerated δ X X Inc := by
    intro h
    obtain ⟨r,_,D,hD,hr⟩ := rectangular_rows hδ h
    refine hBad ⟨D,hD,fun s hs => ⟨r,?_⟩⟩
    have e : sectionAt Inc (f ⟨s,hs⟩) = s := by
      ext y
      constructor
      · rintro ⟨u,hu,hy⟩
        cases f.injective hu
        exact hy
      · exact fun hy => ⟨⟨s,hs⟩,rfl,hy⟩
    exact e ▸ hr (f ⟨s,hs⟩)
  obtain ⟨e⟩ := (Cardinal.le_def X Y).mp (hX.trans_le hY)
  let xy (z : X × X) := (e z.1,e z.2)
  have hinj : Function.Injective xy := fun z z' h => Prod.ext
    (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  refine ⟨xy '' Inc,fun h => hInc ?_⟩
  have heq : xy ⁻¹' (xy '' Inc) = Inc := Set.preimage_image_eq _ hinj
  exact heq ▸ h.pullback e e

end
end InvariantsUniversality.RankPacking

#print axioms InvariantsUniversality.RankPacking.evaluator_local_obstruction
