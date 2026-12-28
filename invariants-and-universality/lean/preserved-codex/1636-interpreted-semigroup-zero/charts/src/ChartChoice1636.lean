import ChartTransport1636

/-! Uniform internal choice for relations whose truth has been computed.
The index set may itself be an arbitrary internal object. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]

theorem Local.choose_graph {Q : ∀ V : Ultra A, Obj V → Obj V → Prop}
    (hl : ∀ x y, Local (fun V => Q V (obj V x) (obj V y))) (U : Ultra A) (X : Obj U)
    (all : ∀ x ∈ X, ∃ y, Q U x y) :
    ∃ Y G, Arr G X Y ∧ ∀ x y, Edge G x y → Q U x y := by
  obtain ⟨D,rfl⟩ := onto U X
  choose f hf using fun i : D.idx => Local.select (S := fun V => Q V (obj V (D.item i)))
    (hl (D.item i))
  let Y := listName f
  let g := choices D f
  have a : Arr (obj U g) (obj U D) (obj U Y) := by
    constructor
    · intro z hz
      obtain ⟨w,rfl⟩ := onto U z
      rw [prod_obj,mem_obj]
      refine U.up (iSup_le fun i => member (revN inf_le_right) ?_) hz
      change _ ≤ mem (pair (D.item i) (f i)) (prodName D Y)
      rw [productB]
      exact le_inf (inf_le_left.trans (inf_le_left.trans (entry_mem D i)))
        (le_top.trans (entry_mem Y i))
    · intro x hx
      obtain ⟨w,rfl⟩ := onto U x
      have l : mem w D ≤ ⨆ y, mem y Y ⊓ mem (pair w y) g := by
        refine (first_cover D w).trans (iSup_le fun i => le_iSup_of_le (f i)
          (le_inf (le_top.trans (entry_mem Y i)) ?_))
        unfold g
        rw [choices_at]
        exact le_iSup_of_le i (le_inf inf_le_left (le_inf inf_le_right reflN))
      obtain ⟨y,hy⟩ := (witness U ((Stable.inside Y).and (stable_edge g w))).mp (U.up l hx)
      obtain ⟨ty,ey⟩ := (both U).mp hy
      refine ⟨obj U y,⟨ty,(edge_obj U ..).mpr ey⟩,fun z hz => ?_⟩
      obtain ⟨v,rfl⟩ := onto U z
      exact (eq_obj U).mpr (U.up (choices_single D f w v y) (U.meet ((edge_obj U ..).mp hz.2) ey))
  refine ⟨_,_,a,fun x y e => ?_⟩
  obtain ⟨b,rfl⟩ := onto U x
  obtain ⟨c,rfl⟩ := onto U y
  obtain ⟨z,hz⟩ := all _ (a.bounds e).1
  obtain ⟨d,rfl⟩ := onto U z
  obtain ⟨p,hp⟩ := hl b d
  obtain ⟨q,hq⟩ := hl b c
  dsimp only at hp hq
  rw [hq]
  rw [edge_obj,show g = choices D f from rfl,choices_at] at e
  refine U.up ?_ (U.meet e ((hp U).mp hz))
  rw [iSup_inf_eq]
  refine iSup_le fun i => detected fun V hv => ?_
  obtain ⟨h1,h2⟩ := (both V).mp hv
  obtain ⟨hu,hw⟩ := (both V).mp ((both V).mp h1).2
  have t := (hp V).mpr h2
  rw [(eq_obj V).mpr hu] at t
  apply (hq V).mp
  rw [(eq_obj V).mpr hu,(eq_obj V).mpr hw]
  exact hf i V ⟨_,t⟩
end IU.Model1636.Extension
