import IU622Cardinal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410 IU823FO IU622F

universe u
namespace IU621.Native

/-- The three restrictions have tag-preserving maps to one and the same
internally constructed product. Keep each graph, not just its cardinality. -/
def CommonProduct (M : Model.{u}) (κ C D₀ Dₚ Dₖ : M.obj) : Prop :=
  ∃ U f₀ fₚ fₖ,
    (∀ z, M.mem z U ↔ ∃ i x, M.mem i κ ∧ M.mem x C ∧ z = M.ordered i x) ∧
    TagMap M f₀ D₀ U ∧ TagMap M fₚ Dₚ U ∧ TagMap M fₖ Dₖ U

theorem common_product {M : Model.{u}} {κ C D₀ Dₚ Dₖ : M.obj}
    (d₀ : ToProduct M κ C D₀) (dₚ : ToProduct M κ C Dₚ) (dₖ : ToProduct M κ C Dₖ) :
    CommonProduct M κ C D₀ Dₚ Dₖ := by
  obtain ⟨U,f₀,hu,hf₀⟩ := d₀
  obtain ⟨V,fₚ,hv,hfₚ⟩ := dₚ
  obtain ⟨W,fₖ,hw,hfₖ⟩ := dₖ
  have ev : V = U := M.ext V U (fun x => (hv x).trans (hu x).symm)
  have ew : W = U := M.ext W U (fun x => (hw x).trans (hu x).symm)
  subst V W
  exact ⟨U,f₀,fₚ,fₖ,hu,hf₀,hfₚ,hfₖ⟩

/-- In addition to both tagged restrictions, preserve the concrete
transport between them. The tag-preserving cancellation is the
already checked §6.2.2 module, not a new Cantor–Bernstein proof. -/
theorem transports_of_common_product {M : Model.{u}} {mode : IU622.Mode}
    (L : IU622.Data (native M) mode) {P K A B : M.obj}
    (hp : IU622.Restriction (native M) L.E L.C L.κ P A)
    (hk : IU622.Restriction (native M) L.E L.C L.κ K B)
    (same : CommonProduct M L.κ L.C L.D A B) :
    ∃ ap bk pk kp, TagMap M ap A L.D ∧ TagMap M bk B L.D ∧ TagMap M pk A B ∧ TagMap M kp B A := by
  obtain ⟨_,_,_,_,_,f₀,fₚ,fₖ⟩ := same
  have paired {R S : M.obj} (h : IU622.Restriction (native M) L.E L.C L.κ R S) :
      ∀ z, M.mem z S → ∃ i x, z = M.ordered i x := by
    intro z hz
    obtain ⟨i,_,a,_,_,_,e⟩ := (h z).mp hz
    exact ⟨i,a,e⟩
  obtain ⟨ap,ap'⟩ := cancel_graphs fₚ f₀ (paired L.tagged)
  obtain ⟨bk,bk'⟩ := cancel_graphs fₖ f₀ (paired L.tagged)
  obtain ⟨pk,pk'⟩ := cancel_graphs fₚ fₖ (paired hk)
  obtain ⟨kp,kp'⟩ := cancel_graphs fₖ fₚ (paired hp)
  exact ⟨ap,bk,pk,kp,ap',bk',pk',kp'⟩

/-- Same-model join for the two perfect restrictions. To execute it,
apply the original Recipient.toProduct to three actual restrictions
using one proved class selector; the output records the common-product graphs and four transports. -/
theorem product_and_restriction_transport {M : Model.{u}} {mode : IU622.Mode}
    (L : IU622.Data (native M) mode) {P K A B : M.obj}
    (hp : IU622.Restriction (native M) L.E L.C L.κ P A)
    (hk : IU622.Restriction (native M) L.E L.C L.κ K B)
    (d₀ : ToProduct M L.κ L.C L.D) (dₚ : ToProduct M L.κ L.C A)
    (dₖ : ToProduct M L.κ L.C B) :
    CommonProduct M L.κ L.C L.D A B ∧
      ∃ ap bk pk kp, TagMap M ap A L.D ∧ TagMap M bk B L.D ∧ TagMap M pk A B ∧ TagMap M kp B A := by
  have common := common_product d₀ dₚ dₖ
  exact ⟨common,transports_of_common_product L hp hk common⟩

#print axioms common_product
#print axioms transports_of_common_product
#print axioms product_and_restriction_transport
#check product_and_restriction_transport

end IU621.Native
