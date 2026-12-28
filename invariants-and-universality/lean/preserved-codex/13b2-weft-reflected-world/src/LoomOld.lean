import LoomDigits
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

theorem settled_value (r : FirstTrace.Roster V U X P) (h : FilterOver V U P F)
    (d : V.mem a F) (s : Settles V P N i a) :
    (∃ t, V.mem t F ∧ V.atPair N i t) ↔ Support V P N a i := by
  constructor
  · rintro ⟨t,m,w⟩
    obtain ⟨_,y,u,l⟩ := h.directed _ _ d m
    exact s.resolve_right fun no => (no _ (h.sub _ m) w).blocks (r.ok (h.sub _ y)) u l
  rintro ⟨t,m,w,l⟩
  exact ⟨_,h.weaker _ _ d m l,w⟩

theorem real_condition (o : LocalOps V U) (c : BitCuts V U)
    (r : FirstTrace.Roster V U X P) (g : FilterOver V U P F)
    (n : V.mem N U) :
    ∃ a x, V.mem a F ∧ V.mem x X ∧
      ∀ F R u, FilterOver V U P F → V.mem a F → Read.Evaluation V U F R u →
        ∀ i, V.mem i V.omega → (V.mem i (V.app u N) ↔ V.mem i x) := by
  obtain ⟨M,h,t⟩ := name_table o.1 r.order r.model.omega n
  obtain ⟨a,y,l⟩ := meet_question g (c _ _ r.order h).2 (by
    intro p m
    obtain ⟨b,z,w,j⟩ := decide_bits o c r h m
    exact ⟨_,⟨z,m,w⟩,j⟩)
  obtain ⟨x,i,w⟩ := o.2.2.2.2.2.1 _ _ _ _ r.order r.model.omega h
    ((r.entries _).mp (g.sub _ y)).1
  have real := (V.laws.power_spec _ _).mpr (fun _ e => ((w _).mp e).1)
  refine ⟨_,_,y,(r.points _).mpr ⟨i,real⟩,?_⟩
  intro F R u f k e j d
  exact (t _ _ _ f e _ d).trans ((settled_value r f k (l _ d)).trans
    ((w j).trans (and_iff_right d)).symm)

theorem no_new_digits (o : LocalOps V U) (c : BitCuts V U)
    (r : FirstTrace.Roster V U X P) (g : FilterOver V U P F)
    (z : Read.Evaluation V U F R u) (n : V.mem N U)
    (b : V.sub (V.app u N) V.omega) : V.mem (V.app u N) X := by
  obtain ⟨_,x,h,m,y⟩ := real_condition o c r g n
  have sub := (V.laws.power_spec _ _).mp ((r.points _).mp m).2
  have e := y _ _ _ g h z
  exact (V.laws.ext _ _ fun i => ⟨fun j => (e _ (b _ j)).mp j,
    fun j => (e _ (sub _ j)).mpr j⟩).symm ▸ m

end IU13B2.Dyadic.InternalTree.Loom
