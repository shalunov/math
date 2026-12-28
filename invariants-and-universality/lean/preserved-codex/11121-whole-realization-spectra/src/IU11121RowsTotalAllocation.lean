import IU11121RowsPartition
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


theorem whole_portion (box : ProdSet V.toSets i y p)
    (sub : V.sub a p) (rep : ∀ z, SomeCell V J z ↔ V.mem z a)
    (pt : Portion V i J t) : t = a := by
  apply V.laws.ext
  intro z
  rw [pt,rep]
  apply and_iff_right_of_imp
  intro mz
  obtain ⟨x,v,mx,_,rfl⟩ := (box _).mp (sub _ mz)
  exact row_at.mpr mx

theorem whole_allocation (pr : Probability V.toSets i b μ)
    (prod : Product V.toSets i b y c p d) (joint : Probability V.toSets p d ν)
    (cover : ∀ z, SomeCell V D z ↔ V.mem z p)
    (alloc : Allocation V i b μ y c d f ν D i s h) :
    Part V i b μ y c f h i ∧
    ∀ a J, V.mem a d → V.sub J D → (∀ z, SomeCell V J z ↔ V.mem z a) →
      ∃ u, V.mem u b ∧ (∀ x, V.mem x u ↔ V.mem x i ∧ V.atPair a x (V.app h x)) ∧
        V.app μ u = V.app ν a := by
  obtain ⟨t,mt,pt,eq⟩ := total_portion alloc
  have te := whole_portion prod.1 (fun _ m => m) cover pt
  subst t
  obtain ⟨ms,si,ph,_,matchs⟩ := alloc
  have mc := (probability_charge pr).1
  have nc := (probability_charge joint).1
  have full : V.app μ s = V.app μ i := by
    rw [← qty_val mc ms,eq,qty_val nc joint.1.2.1]
    exact same_unit joint.2.2.2.2.1 pr.2.2.2.2.1
  have al := sigma_field pr.1
  have mz := inO al al.2.1 ms
  have zero := (complement_zero_iff pr ms).mpr full
  refine ⟨⟨ph.1,?_⟩,?_⟩
  · intro a ma ai miss
    apply split_null V.laws pr ma mz zero
    intro v mv diff
    refine ph.2 _ mv ?_ (fun _ m => miss _ ((diff _).mp m).1)
    intro x mx
    obtain ⟨m,n⟩ := (diff _).mp mx
    exact Classical.byContradiction fun h => n ((onO _ _ _ _).mpr ⟨ai _ m,h⟩)
  intro a J ma sub rep
  obtain ⟨v,w,_,mw,pv,pw,ev⟩ := matchs _ sub
  have eq := whole_portion prod.1 (event_subset joint.1 ma) rep pv
  subst v
  obtain ⟨u,mu,read⟩ := selector_event pr.1 prod ph.1 ma
  refine ⟨u,mu,read,?_⟩
  have wu : w = meetE V u s := by
    apply V.laws.ext
    intro x
    rw [pw,rep,onM,read]
    exact ⟨fun k => ⟨⟨si _ k.1,k.2⟩,k.1⟩,fun k => ⟨k.2,k.1.2⟩⟩
  have le := charge_le al (probability_charge pr) mz (inO al mu ms) (by
    intro x m
    obtain ⟨a,b⟩ := (onO _ _ _ _).mp m
    exact (onO _ _ _ _).mpr ⟨field_sub al mu _ a,b⟩)
  rw [(qty_zero mc mz).mpr zero] at le
  have split := charge_split al (probability_charge pr) mu ms
  rw [le_antisymm le (amount_nonneg _),add_zero,← wu,ev] at split
  rw [← qty_val mc mu,← split,qty_val nc ma]

end
end IU11121.Spectra.FreshRows
