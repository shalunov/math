import FaceMiss1794

/-! Direct application to a family of decoder names in §17.9.5.
The family can be indexed by any ground set of the indicated size. The
decoder graphs, target values and shared face labels are all W-names. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name
universe u
variable {B I J : Type u} [CompleteBooleanAlgebra B] {κ θ : Cardinal.{u}} {p : B}

theorem FaceResult.omitDecoders [Nontrivial I] {X : I → Type u}
    (h : FaceResult B κ θ X) (hj : #J < 2 ^ κ) (D : J → Name B)
    (hd : ∀ j, p ≤ outputDecoder I κ (Cantor B) (D j)) :
    ∃ A : Tuple X → Name B,
      (∀ x, p ≤ sub (A x) (check (ordPreset (ℵ₀ : Cardinal.{u}).ord))) ∧
      ∀ (j : J) (f : TaggedFace X → Name B),
        p ⊓ ((⨅ a, mem (f a) (check (ordPreset κ.ord))) ⊓
          ⨅ x : Tuple X, atTuple (D j) (fun i => f (tag X x i)) (A x)) = ⊥ := by
  let τ := (#J).ord
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType (#J))
  let g (z : τ.ToType × PUnit.{u+1}) := D (e z.1)
  have hl : p ≤ outputList (faceSystem X) κ (Cantor B) τ (graph g) := by
    refine le_inf (le_top.trans (Raw.family_graph g).1.ge)
      (le_iInf fun j => le_iInf fun s => ?_)
    exact output_decoder_congr (le_top.trans ((graph_read g (j,s)).ge.trans_eq
      (beq_symm _ _))) (hd (e j))
  obtain ⟨A,ha,hm⟩ := h.omitList (ord_lt_ord.mpr hj) hl
  let value (x : Tuple X) := Raw.read A (⟨PUnit.unit,x⟩ : (faceSystem X).Entry)
  refine ⟨value,fun x => ?_,fun j f => ?_⟩
  · rw [← Power.mem_name]
    exact (ha.trans inf_le_right).trans (iInf_le _ (⟨PUnit.unit,x⟩ : (faceSystem X).Entry))
  obtain ⟨k,rfl⟩ := e.surjective j
  apply bot_unique
  apply le_trans _ (hm k (graph f)).le
  refine inf_le_inf_left _ (inf_le_inf ?_ (le_iInf fun x => ?_))
  · refine le_inf (le_top.trans (Raw.family_graph f).1.ge) (le_iInf fun a => ?_)
    exact (le_inf (le_top.trans ((graph_read f a).ge.trans_eq (beq_symm _ _)))
      (iInf_le _ a)).trans (mem_congr_item _ _ _)
  · exact transport (le_top.trans ((graph_read g (k,PUnit.unit)).ge.trans_eq (beq_symm _ _)))
      (fun i => le_top.trans ((graph_read f (tag X x i)).ge.trans_eq (beq_symm _ _)))
      (le_top.trans (beq_refl _).ge) (iInf_le _ x)

end IU1794
end
#print axioms IU1794.FaceResult.omitDecoders
