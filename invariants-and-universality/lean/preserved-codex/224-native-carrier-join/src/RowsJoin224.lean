import RulesJoin224
import IU222Prune
open IU16410 IU823FO IU222FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {M : Model.{u}} {I J a b r i H L G T U f : M.obj}

theorem valid {z : M.obj} (h : M.mem z (M.power M.omega)) :
    (view M z).v = z ∧ IU224.tape M z = view M z := by
  let x : Real M := ⟨z,(M.power_spec _ _).mp h⟩
  change (view M x.v).v = x.v ∧ IU224.tape M x.v = view M x.v
  rw [view_eq,IU224.tape_val]
  exact ⟨rfl,rfl⟩

theorem raw : Rows M I r ↔ IU224.Maps M I (M.power M.omega) r := by
  constructor
  · intro h
    exact ⟨fun j hj => by
      rw [array_read h hj]; exact (M.power_spec _ _).mpr (row M r j).sub,
      fun z => (h z).trans (exists_congr fun j => and_congr_right fun hj => by
        simp only [show (row M r j).v = read M r j from (array_read h hj).symm])⟩
  intro h z
  exact (h.2 z).trans (exists_congr fun j => and_congr_right fun hj => by
    simp only [IU222FO.row,(valid (h.1 j hj)).1])

theorem degMap : DegreesAt M I r ↔ IU224.Maps M I (IU224.degrees M) r := by
  unfold DegreesAt IU224.Maps
  rw [and_comm]
  exact and_congr_left fun _ => forall_congr' fun j => imp_congr_right fun _ =>
    (exists_congr fun _ => eq_comm).trans (IU224.deg_mem _).symm

theorem sameDraw (ha : Rows M I a) (hr : Rows M I r) :
    IU224.draw M I a r = draw M I a r := by
  apply array_eq (IU224.draw_maps _ _ (raw.mp ha) (raw.mp hr)).2 (drawn _ _ _ _)
  intro j hj
  rw [IU224.sample_row _ _ hj (raw.mp ha) (raw.mp hr),
    (valid ((raw.mp ha).1 _ hj)).2,(valid ((raw.mp hr).1 _ hj)).2]
  rfl

theorem marks {F d : M.obj} (ha : Rows M I a) (hr : Rows M I r)
    (hd : M.mem d (IU224.degrees M)) :
    Exact M I F a r d ↔ ∀ j, M.mem j F ↔ M.mem j I ∧
      IU224.leD M (read M (IU224.draw M I a r) j) d := by
  rw [sameDraw ha hr]
  refine forall_congr' fun j => iff_congr Iff.rfl (and_congr_right fun hj => ?_)
  rw [array_read (drawn _ _ _ _) hj]
  constructor
  · rintro ⟨y,rfl,h⟩
    exact (IU224.order_read _ _).mpr h
  intro h
  unfold IU224.leD at h
  obtain ⟨y,rfl⟩ := (IU224.deg_mem _).mp hd
  exact ⟨y,rfl,(IU224.order_read _ _).mp h⟩

end Joined224
