import LoomWorld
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
theorem world_roster (h : Universe V k d H) (ω : V.mem V.omega H)
    (c : V.mem (C V) H) (p : V.mem (pres V).carrier H) :
    FirstTrace.Roster V H (C V) (pres V).carrier := by
  refine ⟨world_fragment h ω,c,fun _ => ⟨fun i => ⟨h.transitive _ c _ i,i⟩,And.right⟩,p,?_⟩
  intro x
  constructor
  · intro m
    obtain ⟨a,b,⟨A,n,t⟩,z⟩ := ((pres V).valid _).mp m
    have y : V.sub A (C V) := by
      intro i l
      obtain ⟨_,v⟩ := (t _).mp l
      obtain ⟨_,_,w,_,e⟩ := a _ v
      exact (ordered_inj (M := V) e).1.symm ▸ w
    exact ⟨h.transitive _ p _ m,a,b,⟨_,bounded_count h ω (h.subset c y) n,t⟩,z⟩
  rintro ⟨_,a,b,⟨_,n,t⟩,z⟩
  exact ((pres V).valid _).mpr ⟨a,b,⟨_,n.count,t⟩,z⟩

def FragmentAt (W : Stock V) (U X P Q S : V.obj) :=
  StageOps V U ∧ FirstTrace.Roster V U X P ∧ Portion V U W.Q Q ∧
    V.mem Q U ∧ ValidStems W S ∧ V.mem S U

theorem world (W : Stock V) (h : Universe V k d H) (ω : V.mem V.omega H)
    (c : V.mem (C V) H) (p : V.mem (pres V).carrier H) (q : V.mem W.Q H)
    (v : ValidStems W S) : FragmentAt W H (C V) (pres V).carrier W.Q S :=
  ⟨regular_ops_stage h ω,world_roster h ω c p,
    fun _ => ⟨fun i => ⟨h.transitive _ q _ i,i⟩,And.right⟩,q,v,regular_stems h ω v⟩

theorem world_above (W : Stock V) (A : V.obj) :
    ∃ k d H S, Universe V k d H ∧ V.mem A H ∧ FragmentAt W H (C V) (pres V).carrier W.Q S := by
  obtain ⟨k,d,H,h,m,i⟩ :=
    universe_above V (V.ordered (V.ordered A W.Q) (V.ordered (C V) (pres V).carrier))
  have t := h.transitive
  obtain ⟨l,y⟩ := components t m
  obtain ⟨n,q⟩ := components t l
  obtain ⟨c,p⟩ := components t y
  obtain ⟨_,v⟩ := valid_stems_exist W
  exact ⟨_,_,_,_,h,n,world W h i c p q v⟩

end IU13B2.Dyadic.InternalTree.Loom
