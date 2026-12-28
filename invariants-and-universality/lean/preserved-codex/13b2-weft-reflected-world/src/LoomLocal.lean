import LoomCuts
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
def LocalOps (V : ZFCModel.{0}) (U : V.obj) :=
  FragmentOps V U ∧ CountOps V U ∧ TickOps V U ∧ UnionOps V U ∧ PinCuts V U

theorem regular_local (h : Universe V k d H) (ω : V.mem V.omega H) : LocalOps V H :=
  ⟨regular_fragment h ω,regular_count h ω,regular_tick h ω,regular_union h ω,regular_pins h⟩

theorem local_register (o : LocalOps V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (g : FilterOver V U P F) (e : Edges V X Q (V.sUnion F) L)
    (n : V.mem N U) (t : ReadsTable V Q N F B) (m : Maximal V Q L B) :
    SmallIn V U B ∧ (∃ R, V.mem R U ∧ StemCode.Roster V B R) ∧
    ∃ a, V.mem a F ∧ Fixed V a B ∧ (∀ i, V.mem i B ↔ V.mem i Q ∧ Support V P N a i) := by
  obtain ⟨b,c,y,u,z⟩ := o
  have l := local_stems b.1.toOperations c v s
  have j := local_single r g w e m
  obtain ⟨a,i,p⟩ := meet_question g (z.1 _ _ _ _ r.order q n s) (by
    intro x h
    obtain ⟨_,d,k,f⟩ := pin_all b.1.toBasis y u c r w q n l h
    exact ⟨_,⟨d,h,k⟩,f⟩)
  obtain ⟨eq,h⟩ := pin_exact r g w v j t i p
  obtain ⟨D,d,f⟩ := z.2.1 _ _ _ _ r.order q n ((r.entries _).mp (g.sub _ i)).1
  have a₀ : D = B := V.laws.ext _ _ (fun x => (f _).trans (eq x).symm)
  have sm := single_in r.model z v l (a₀ ▸ d : V.mem B U) (fun _ k => ((w _).mp (m.1 _ k)).2) j
  exact ⟨sm,roster_in r.model c sm,_,i,h,eq⟩

theorem named_register (o : LocalOps V U) (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (n : V.mem N U) :
    ∃ M, V.mem M U ∧ ∀ F R v L, FilterOver V U P F → Read.Evaluation V U F R v →
      Edges V X Q (V.sUnion F) L → Maximal V Q L (V.app v N) →
      ReadsTable V Q M F (V.app v N) ∧ SmallIn V U (V.app v N) ∧
      (∃ Y, V.mem Y U ∧ StemCode.Roster V (V.app v N) Y) ∧
      ∃ a, V.mem a F ∧ Fixed V a (V.app v N) ∧
        (∀ i, V.mem i (V.app v N) ↔ V.mem i Q ∧ Support V P M a i) := by
  obtain ⟨M,h,t⟩ := translate_name o.1 r.order q n
  refine ⟨M,h,?_⟩
  intro F R u L g b e m
  have k := t _ _ _ g b m.1
  exact ⟨k,local_register o r w q v s g e h k m⟩

end IU13B2.Dyadic.InternalTree.Loom
