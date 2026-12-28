import LoomVariable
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

theorem execution_event (f : BorelMap V F) (h : BorelMap V g) (π : V.obj) :
    Event V (fun x => Execute V V.omega V.empty V.one π (V.app F x) (V.app g x)) := by
  let a := push V.omega (push π (push F (push g (push V.one (V.env V.empty)))))
  obtain ⟨_,s⟩ := V.relate V.omega (C V) a (fun r =>
    ReadFlag V (r 3) (r 4) (r 7) (r 7) (r 7) (r 0) (r 1) → Playing V (r 5) (r 0) (r 1))
    (by unfold ReadFlag Playing MarkedBit Position Address; int16410)
  change V.Rel V.omega (C V) _ (fun n x =>
    ReadFlag V π F V.empty V.empty V.empty n x → Playing V g n x) at s
  obtain ⟨_,l⟩ := V.relate V.omega (C V) a (fun r =>
    ∃ j, V.mem j (r 2) ∧ ¬ Alarm V (r 2) (r 3) (r 4) (r 5) (r 6) (r 0) j (r 1))
    (by unfold Alarm Playing ReadFlag MarkedBit Position Address; int16410)
  change V.Rel V.omega (C V) _ (fun i x =>
    ∃ j, V.mem j V.omega ∧ ¬ Alarm V V.omega π F g V.one i j x) at l
  have v := event_all s (fun n _ => (flag_event f _ _ _ _ n).imp (playing_event h _))
  have u := event_all l (fun i _ => rate_event f h _ _ i)
  apply (v.both u).agree
  intro t b
  have read (z i j n) : ReadFlag V π F z i j n t ↔ MarkedBit V π (V.app F t) z i j n :=
    ⟨fun ⟨_,p,q⟩ => (map_at f.1 p).symm ▸ q,fun k => ⟨_,(f.1.2 _ b).2,k⟩⟩
  have play (n) : Playing V g n t ↔ V.mem n (V.app g t) :=
    ⟨fun ⟨_,p,q⟩ => (map_at h.1 p).symm ▸ q,fun k => ⟨_,(h.1.2 _ b).2,k⟩⟩
  unfold Execute Alarm
  simp only [read,play]
  refine and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => not_congr (exists_congr fun n => ?_)
  exact ⟨fun k => k.2,fun k => ⟨(V.laws.power_spec _ _).mp (h.1.2 _ b).1 _ k.1,k⟩⟩

theorem variable_test (f : BorelMap V F) (π i : V.obj) :
    ∃ g Z, Playback V π i g ∧ BorelC V Z ∧ ∀ x, V.mem x (C V) →
      (V.mem x Z ↔ Execute V V.omega V.empty V.one π (V.app F x) (V.app g x)) := by
  obtain ⟨g,w⟩ := playback V π i
  obtain ⟨Z,b,z⟩ := execution_event f w.1 π
  exact ⟨_,_,w,b,z⟩

end IU13B2.Dyadic.InternalTree.Loom
