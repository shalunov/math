import IU11121RowsGenericHit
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def LeastNode (V : ZFCModel.{0}) (p r : V.obj) :=
  (∃ v, V.atPair p r v) ∧ ∀ s v, V.atPair p s v → V.sub r s

def RootValue (V : ZFCModel.{0}) (p i w : V.obj) :=
  ∃ r, LeastNode V p r ∧ V.atPair r i w

theorem least_iff (tree : InternalTree.Tree V.toSets κ Φ N p T r) :
    LeastNode V p t ↔ t = r := by
  obtain ⟨_,mp⟩ := tree.1
  constructor
  · rintro ⟨⟨v,ev⟩,least⟩
    exact sub_eq (V:=V) (least _ _ (mp.2 _ tree.2.1).2)
      (tree.2.2 _ (pair_domain mp ev).1).1
  rintro rfl
  exact ⟨⟨_,(mp.2 _ tree.2.1).2⟩,fun _ _ e => (tree.2.2 _ (pair_domain mp e).1).1⟩

theorem root_value (tree : InternalTree.Tree V.toSets κ Φ N p T r) :
    RootValue V p i w ↔ V.atPair r i w := by
  unfold RootValue
  constructor
  · rintro ⟨s,h,e⟩
    rwa [← (least_iff tree).mp h]
  exact fun e => ⟨r,(least_iff tree).mpr rfl,e⟩

theorem BaseChange.pair_down (h : BaseChange V W ι) (mf : V.Map f a b)
    {u v : W.obj} (edge : W.atPair (ι f) u v) :
    ∃ x y, V.atPair f x y ∧ ι x = u ∧ ι y = v := by
  obtain ⟨z,mz,ez⟩ := (h.members _ _).mp edge
  obtain ⟨x,mx,rfl⟩ := mf.1 _ mz
  rw [h.ordered] at ez
  exact ⟨x,_,(mf.2 _ mx).2,ordered_inj (M:=W) ez⟩

theorem BaseChange.least (h : BaseChange V W ι)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) {v : W.obj} :
    LeastNode W (ι p) v ↔ v = ι r := by
  obtain ⟨_,mp⟩ := tree.1
  have top := (mp.2 _ tree.2.1).2
  constructor
  · rintro ⟨⟨u,e⟩,min⟩
    obtain ⟨x,y,xy,rfl,_⟩ := h.pair_down mp e
    exact sub_eq (V:=W) (min _ _ ((h.edge _ _ _).mpr top))
      ((h.sub _ _).mpr ((tree.2.2 _ (pair_domain mp xy).1).1))
  rintro rfl
  refine ⟨⟨_,(h.edge _ _ _).mpr top⟩,?_⟩
  intro u w uw
  obtain ⟨x,y,xy,rfl,rfl⟩ := h.pair_down mp uw
  exact (h.sub _ _).mpr (tree.2.2 _ (pair_domain mp xy).1).1

theorem BaseChange.root (h : BaseChange V W ι)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) :
    RootValue W (ι p) (ι i) (ι w) ↔ V.atPair r i w := by
  constructor
  · rintro ⟨v,lt,e⟩
    rw [(h.least tree).mp lt] at e
    exact (h.edge _ _ _).mp e
  exact fun e => ⟨_,(h.least tree).mpr rfl,(h.edge _ _ _).mpr e⟩

end
end IU11121.Spectra.FreshRows
