import LoomFix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment

def Pool (V : ZFCModel.{0}) (U P x : V.obj) :=
  ∃ T, V.mem T U ∧ Labels V P T ∧ ∃ u, V.atPair T x u

theorem pool_union (h : Universe V k d H) (m : V.mem x H)
    (l : ∀ y, V.mem y x → Pool V H P y) :
    ∃ T, V.mem T H ∧ Labels V P T ∧ ∀ y, V.mem y x → ∃ u, V.atPair T y u := by
  obtain ⟨_,e⟩ := V.relate x H (V.env P)
    (fun s => Labels V (s 2) (s 1) ∧ ∃ u, V.atPair (s 1) (s 0) u)
    (by apply ZFCModel.D.both; apply dLabels; int16410)
  obtain ⟨g,v,j⟩ := select e l
  obtain ⟨Y,z⟩ := V.cut H (push x (V.env g))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0)) (by int16410)
  have eq (t) : V.mem t Y ↔ ∃ i, V.mem i x ∧ V.app g i = t := by
    constructor
    · intro t₀
      obtain ⟨_,_,i,b⟩ := (z _).mp t₀
      exact ⟨_,i,map_at v b⟩
    rintro ⟨i,a,rfl⟩
    exact (z _).mpr ⟨(v.2 _ a).1,i,a,(v.2 _ a).2⟩
  have s : V.Map g x Y :=
    ⟨v.1,fun _ a => ⟨(eq _).mpr ⟨_,a,rfl⟩,(v.2 _ a).2⟩⟩
  have t := closed_small h (fun _ m => ((z _).mp m).1)
    (ZFCModel.trans (size_of_range s (fun _ i => (eq _).mp i)) (small_mem h m))
  have up {i a b} (y : V.mem i x) (u : V.atPair (V.app g i) a b) :
      V.atPair (V.sUnion Y) a b := (V.laws.union_spec _ _).mpr ⟨_,(s.2 _ y).1,u⟩
  refine ⟨_,InternalTree.small_union h t,?_,?_⟩
  · intro a b n
    obtain ⟨_,v,w⟩ := (V.laws.union_spec _ _).mp n
    obtain ⟨i,y,rfl⟩ := (eq _).mp v
    obtain ⟨l₀,r₀⟩ := (j _ y).1 a b w
    constructor
    · intro u e
      obtain ⟨_,p,t⟩ := l₀ _ e
      exact ⟨_,up y p,t⟩
    intro u p e
    obtain ⟨_,t,q⟩ := r₀ _ _ e
    exact ⟨_,t,up y q⟩
  intro y a
  obtain ⟨_,p⟩ := (j _ a).2
  exact ⟨_,up a p⟩

end IU13B2.Dyadic.InternalTree.Loom
