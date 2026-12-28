import LoomRealTuple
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

def ReadFlag (V : ZFCModel.{0}) (π F z i j n x : V.obj) :=
  ∃ r, V.atPair F x r ∧ MarkedBit V π r z i j n

def Playing (V : ZFCModel.{0}) (g n x : V.obj) :=
  ∃ t, V.atPair g x t ∧ V.mem n t

def Alarm (V : ZFCModel.{0}) (o π F g u i j x : V.obj) :=
  ∃ n, V.mem n o ∧ Playing V g n x ∧ ReadFlag V π F u i j n x

theorem flag_event (f : BorelMap V F) (π z i j n : V.obj) : Event V (ReadFlag V π F z i j n) := by
  have h : Event V (fun t => MarkedBit V π t z i j n) := event_hit (Position V π z i j n)
    (V.cut V.omega (push π (push z (push i (push j (V.env n)))))
      (fun s => Position V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
      (by unfold Position Address; int16410))
  exact (pull_event f h).agree fun _ j =>
    ⟨fun k => ⟨_,(f.1.2 _ j).2,k⟩,fun ⟨_,a,k⟩ => (map_at f.1 a).symm ▸ k⟩

theorem playing_event (h : BorelMap V g) (n : V.obj) : Event V (Playing V g n) :=
  (pull_event h (bit_event V n)).agree fun _ i =>
    ⟨fun k => ⟨_,(h.1.2 _ i).2,k⟩,fun ⟨_,a,k⟩ => (map_at h.1 a).symm ▸ k⟩

theorem alarm_event (f : BorelMap V F) (h : BorelMap V g) (π u i j : V.obj) :
    Event V (Alarm V V.omega π F g u i j) := by
  let a := push π (push F (push g (push u (push i (V.env j)))))
  obtain ⟨_,v⟩ := V.relate V.omega (C V) a (fun s => Playing V (s 4) (s 0) (s 1) ∧
    ReadFlag V (s 2) (s 3) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold Playing ReadFlag MarkedBit Position Address; int16410)
  change V.Rel V.omega (C V) _ (fun n x => Playing V g n x ∧ ReadFlag V π F u i j n x) at v
  exact event_some v fun _ _ => (playing_event h _).both (flag_event f _ _ _ _ _)

theorem rate_event (f : BorelMap V F) (h : BorelMap V g) (π u i : V.obj) :
    Event V (fun x => ∃ j, V.mem j V.omega ∧ ¬ Alarm V V.omega π F g u i j x) := by
  let a := push V.omega (push π (push F (push g (push u (V.env i)))))
  obtain ⟨_,v⟩ := V.relate V.omega (C V) a (fun s =>
    ¬ Alarm V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold Alarm Playing ReadFlag MarkedBit Position Address; int16410)
  change V.Rel V.omega (C V) _ (fun j x => ¬ Alarm V V.omega π F g u i j x) at v
  exact event_some v fun _ _ => (alarm_event f h _ _ _ _).neg

end IU13B2.Dyadic.InternalTree.Loom
