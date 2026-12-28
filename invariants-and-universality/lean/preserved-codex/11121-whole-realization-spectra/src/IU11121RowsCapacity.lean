import IU11121RowsAttachCell
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem row_strip (pr : Probability V.toSets i b μ) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (gr : Graph V.toSets i b y p d μ f ν)
    (mr : V.mem r b) :
    ∃ w, V.mem w d ∧ RegionOf V r p w ∧ qty V ν w = qty V μ r := by
  obtain ⟨w,box,eq⟩ := gr.2.1 r mr
  have mw := prod.2.2.1 _ ⟨_,_,mr,sy.2.1,box⟩
  refine ⟨_,mw,?_,amount_eq ?_⟩
  · intro z
    constructor
    · intro m
      obtain ⟨x,v,mx,mv,rfl⟩ := (box _).mp m
      exact ⟨row_at.mpr mx,(prod_mem prod.1).mpr ⟨event_subset pr.1 mr _ mx,mv⟩⟩
    rintro ⟨⟨x,v,mx,rfl⟩,m⟩
    exact (prod_mem box).mpr ⟨mx,((prod_mem prod.1).mp m).2⟩
  rw [qty_val (probability_charge gr.1).1 mw,eq,qty_val (probability_charge pr).1 mr]

theorem restricted_event (pr : Probability V.toSets i b μ) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (gr : Graph V.toSets i b y p d μ f ν)
    (mr : V.mem r b) (ma : V.mem a d) :
    ∃ v, V.mem v d ∧ RegionOf V r a v := by
  obtain ⟨w,mw,cw,_⟩ := row_strip pr sy prod gr mr
  refine ⟨_,inM (sigma_field gr.1.1) mw ma,fun z => ?_⟩
  rw [onM,cw]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,event_subset gr.1.1 ma _ h.2⟩,h.2⟩⟩

theorem enough_space (pr : Probability V.toSets i b μ) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (gr : Graph V.toSets i b y p d μ f ν)
    (mr : V.mem r b) (alloc : Allocation V i b μ y c d f ν D r s h) (sep : Apart V D a)
    (mv : V.mem v d) (reg : RegionOf V r a v) :
    qty V ν v ≤ qty V μ (omitE V r s) := by
  obtain ⟨w,mw,cw,val⟩ := row_strip pr sy prod gr mr
  obtain ⟨t,mt,pt,eq⟩ := total_portion alloc
  have al := sigma_field gr.1.1
  have dis : Disjoint V.toSets t v := fun _ m n => sep _ ((pt _).mp m).2 ((reg _).mp n).2
  have j := inJ al mt mv
  have sub : V.sub (joinE V t v) w := by
    intro z m
    exact (cw _).mpr ⟨((onJ _ _ _ _).mp m).elim (fun k => ((pt _).mp k).1)
      (fun k => ((reg _).mp k).1),event_subset gr.1.1 j _ m⟩
  apply le_of_add_le_add_left (a := qty V μ s)
  rw [charge_part (sigma_field pr.1) (probability_charge pr) mr alloc.1 alloc.2.1,eq,
    (probability_charge gr.1).2 _ _ _ mt mv dis (onJ _ _ _),← val]
  exact charge_le al (probability_charge gr.1) mw j sub

end
end IU11121.Spectra.FreshRows
