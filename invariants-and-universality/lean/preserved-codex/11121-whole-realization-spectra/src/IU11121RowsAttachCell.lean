import IU11121RowsCombine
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


def RegionOf (V : ZFCModel.{0}) (r a v : V.obj) :=
  ∀ z, V.mem z v ↔ RowIn V r z ∧ V.mem z a

def Apart (V : ZFCModel.{0}) (D a : V.obj) :=
  ∀ z, SomeCell V D z → ¬ V.mem z a

theorem smaller_cells (sub : V.sub J (V.adjoin D a)) :
    ∃ L, V.sub L D ∧ ∀ z, SomeCell V J z ↔ SomeCell V L z ∨ V.mem a J ∧ V.mem z a := by
  let L := omitE V J (V.singleton a)
  have read (x) : V.mem x L ↔ V.mem x J ∧ x ≠ a := by
    unfold L
    rw [onO,singleton_iff V.laws]
  refine ⟨L,fun x m => ((V.adjoin_iff _ _ _).mp (sub _ ((read _).mp m).1)).resolve_right
    ((read _).mp m).2,?_⟩
  intro z
  constructor
  · rintro ⟨x,m,h⟩
    by_cases eq : x = a
    · exact .inr (eq ▸ And.intro m h)
    exact .inl ⟨_,(read _).mpr ⟨m,eq⟩,h⟩
  rintro (⟨x,m,h⟩|⟨m,h⟩)
  · exact ⟨_,((read _).mp m).1,h⟩
  exact ⟨_,m,h⟩

theorem attach_cell (pr : Probability V.toSets i b μ) (joint : Probability V.toSets p d ν)
    (alloc : Allocation V i b μ y c d f ν D r s h) (sep : Apart V D a)
    (mv : V.mem v d) (reg : RegionOf V r a v)
    (mt : V.mem t b) (sub : V.sub t r) (ds : Disjoint V.toSets s t)
    (pg : Part V i b μ y c f g t) (inside : OnEvent V a t g)
    (eq : qty V μ t = qty V ν v) :
    ∃ s' h', Allocation V i b μ y c d f ν (V.adjoin D a) r s' h' := by
  obtain ⟨ms,sr,ph,range,all⟩ := alloc
  obtain ⟨l,part,left,right⟩ := paste_parts pr ms mt ds ph pg
  have al := sigma_field pr.1
  have ad := sigma_field joint.1
  refine ⟨_,_,inJ al ms mt,fun _ m => ((onJ _ _ _ _).mp m).elim (sr _) (sub _),part,?_,?_⟩
  · intro x mx
    rcases (onJ _ _ _ _).mp mx with m|m
    · rw [left _ m]
      obtain ⟨j,mj,hit⟩ := range _ m
      exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inl mj),hit⟩
    rw [right _ m]
    exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inr rfl),inside _ m⟩
  intro J bound
  obtain ⟨L,small,read⟩ := smaller_cells bound
  obtain ⟨w,u,mw,mu,pw,pu,amt⟩ := all _ small
  have old (x) (mx : V.mem x s) :
      SomeCell V J (V.ordered x (V.app l x)) ↔ SomeCell V L (V.ordered x (V.app h x)) := by
    rw [left _ mx,read,or_iff_left (fun h => sep _ (range _ mx) h.2)]
  have new (x) (mx : V.mem x t) : SomeCell V J (V.ordered x (V.app l x)) ↔ V.mem a J := by
    have hit : V.mem (V.ordered x (V.app g x)) a := inside _ mx
    have miss : ¬ SomeCell V L (V.ordered x (V.app g x)) :=
      fun ⟨j,m,h⟩ => sep _ ⟨_,small _ m,h⟩ hit
    rw [right _ mx,read,or_iff_right miss,and_iff_left hit]
  by_cases test : V.mem a J
  · have dis : Disjoint V.toSets w v := by
      intro z m n
      obtain ⟨_,j,mj,hj⟩ := (pw _).mp m
      exact sep _ ⟨j,small _ mj,hj⟩ ((reg _).mp n).2
    have du : Disjoint V.toSets u t := fun _ m => ds _ ((pu _).mp m).1
    refine ⟨_,_,inJ ad mw mv,inJ al mu mt,?_,?_,union_amounts pr joint mw mv mu mt dis du amt eq⟩
    · intro z
      rw [onJ,pw,reg,read,and_iff_right test]
      tauto
    intro x
    rw [onJ,pu,onJ]
    by_cases m : V.mem x t
    · have k := (new _ m).mpr test
      tauto
    by_cases n : V.mem x s
    · rw [old _ n]; tauto
    tauto
  refine ⟨_,_,mw,mu,?_,?_,amt⟩
  · intro z
    rw [pw,read,or_iff_left (fun h => test h.1)]
  intro x
  rw [pu,onJ]
  by_cases m : V.mem x s
  · rw [old _ m]; tauto
  by_cases n : V.mem x t
  · rw [new _ n]; tauto
  tauto

end
end IU11121.Spectra.FreshRows
