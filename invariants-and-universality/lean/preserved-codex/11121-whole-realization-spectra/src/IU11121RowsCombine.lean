import IU11121RowsAllocationCode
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


variable {r₁ r₂ s₁ s₂ h₁ h₂ t₁ t₂ u₁ u₂ : V.obj}

theorem union_amounts (pr : Probability V.toSets i b μ) (joint : Probability V.toSets p d ν)
    (mt : V.mem t₁ d) (mt' : V.mem t₂ d) (mu : V.mem u₁ b) (mu' : V.mem u₂ b)
    (dt : Disjoint V.toSets t₁ t₂) (du : Disjoint V.toSets u₁ u₂)
    (eq : qty V μ u₁ = qty V ν t₁) (eq' : qty V μ u₂ = qty V ν t₂) :
    qty V μ (joinE V u₁ u₂) = qty V ν (joinE V t₁ t₂) := by
  rw [← (probability_charge pr).2 _ _ _ mu mu' du (onJ _ _ _),eq,eq']
  exact (probability_charge joint).2 _ _ _ mt mt' dt (onJ _ _ _)

theorem combine_regions (pr : Probability V.toSets i b μ) (joint : Probability V.toSets p d ν)
    (dis : Disjoint V.toSets r₁ r₂)
    (one : Allocation V i b μ y c d f ν D r₁ s₁ h₁)
    (two : Allocation V i b μ y c d f ν D r₂ s₂ h₂) :
    ∃ s h, Allocation V i b μ y c d f ν D (joinE V r₁ r₂) s h := by
  obtain ⟨m1,b1,ph1,val1,all1⟩ := one
  obtain ⟨m2,b2,ph2,val2,all2⟩ := two
  have ds : Disjoint V.toSets s₁ s₂ := fun x m n => dis _ (b1 _ m) (b2 _ n)
  obtain ⟨h,part,left,right⟩ := paste_parts pr m1 m2 ds ph1 ph2
  have al := sigma_field pr.1
  have ad := sigma_field joint.1
  refine ⟨_,_,inJ al m1 m2,?_,part,?_,?_⟩
  · exact fun _ m => (onJ _ _ _ _).mpr (((onJ _ _ _ _).mp m).imp (b1 _) (b2 _))
  · intro x m
    rcases (onJ _ _ _ _).mp m with mx|mx
    · rw [left _ mx]; exact val1 _ mx
    rw [right _ mx]; exact val2 _ mx
  intro J sub
  obtain ⟨t,u,mt,mu,pt,pu,eq⟩ := all1 _ sub
  obtain ⟨v,w,mv,mw,pv,pw,ev⟩ := all2 _ sub
  have dt : Disjoint V.toSets t v :=
    fun _ m n => row_disjoint dis ((pt _).mp m).1 ((pv _).mp n).1
  have du : Disjoint V.toSets u w := fun _ m n => ds _ ((pu _).mp m).1 ((pw _).mp n).1
  refine ⟨_,_,inJ ad mt mv,inJ al mu mw,?_,?_,union_amounts pr joint mt mv mu mw dt du eq ev⟩
  · intro z
    rw [onJ,pt,pv,row_union]
    tauto
  · intro x
    rw [onJ,pu,pw,onJ]
    by_cases a : V.mem x s₁
    · have n := ds x a
      rw [left _ a]
      tauto
    by_cases b : V.mem x s₂
    · rw [right _ b]
      tauto
    tauto

theorem total_portion (alloc : Allocation V i b μ y c d f ν D r s h) :
    ∃ t, V.mem t d ∧ Portion V r D t ∧ qty V μ s = qty V ν t := by
  obtain ⟨t,u,mt,_,pt,pu,eq⟩ := alloc.2.2.2.2 D (fun _ m => m)
  have e := V.laws.ext u s fun x => (pu x).trans (and_iff_left_of_imp (alloc.2.2.2.1 _))
  exact ⟨t,mt,pt,e ▸ eq⟩

end
end IU11121.Spectra.FreshRows
