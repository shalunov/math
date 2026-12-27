import IU11122GroundRayRecipes

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b S c g Q K H R A B L U e t n x y q p i l r z u δ f : V.obj}

/-- Read an internal table of events by graph witnesses, with no
application of the table outside its rational domain. -/
def RayEventRow (V : ZFCModel.{0}) (Q B x u : V.obj) :=
  ∀ q, V.mem q u ↔ V.mem q Q ∧ ∃ a, V.atPair B q a ∧ V.mem x a

theorem dRayEventRow (V : ZFCModel.{0}) (Q B x u : Nat) :
    V.D (fun s => RayEventRow V (s Q) (s B) (s x) (s u)) := by
  unfold RayEventRow
  repeat' first | apply D.every | apply D.iff | apply D.both | apply D.some |
    apply D.atom | apply D.atPair

theorem ray_event_row_exists (V : ZFCModel.{0}) (Q B x : V.obj) :
    ∃! u, V.mem u (V.power Q) ∧ RayEventRow V Q B x u := by
  obtain ⟨u,hu⟩ := V.cut Q (push B (V.env x))
    (fun s => ∃ a, V.atPair (s 1) (s 0) a ∧ V.mem (s 2) a)
    (D.some ((D.atPair V 2 1 0).both (D.atom V 3 0)))
  change RayEventRow V Q B x u at hu
  refine ⟨u,⟨(V.laws.power_spec _ _).mpr (fun q m => ((hu q).mp m).1),hu⟩,?_⟩
  exact fun v hv => V.laws.ext v u fun q => (hv.2 q).trans (hu q).symm

theorem ray_event_row_iff (mb : V.Map B Q b) (row : RayEventRow V Q B x u) (q : V.obj) :
    V.mem q u ↔ V.mem q Q ∧ V.mem x (V.app B q) := by
  rw [row q]
  refine and_congr_right fun mq => ?_
  constructor
  · rintro ⟨a,edge,hit⟩
    rw [map_at mb edge]
    exact hit
  exact fun hit => ⟨_,(mb.2 _ mq).2,hit⟩

theorem ray_event_row_graph (V : ZFCModel.{0}) (X Q B : V.obj) :
    ∃ U, V.Map U X (V.power Q) ∧ ∀ x, V.mem x X → RayEventRow V Q B x (V.app U x) := by
  obtain ⟨r,rel⟩ := V.relate X (V.power Q) (push Q (V.env B))
    (fun s => RayEventRow V (s 2) (s 3) (s 0) (s 1)) (dRayEventRow V 5 6 0 1)
  change V.Rel X (V.power Q) r (RayEventRow V Q B) at rel
  exact select rel (fun x _ => (ray_event_row_exists V Q B x).exists)

/-- Every cylinder has a measurable inverse image. Codes outside the
pool always give the false event. -/
theorem ray_event_row_meas (sig : Sigma V.toSets X b) (rd : Rays V (V.power Q) δ)
    (mb : V.Map B Q b) (mu : V.Map U X (V.power Q))
    (rows : ∀ x, V.mem x X → RayEventRow V Q B x (V.app U x)) :
    Meas V.toSets X b (V.power Q) δ U := by
  apply ray_meas sig rd mu
  intro q
  by_cases mq : V.mem q Q
  · exact ⟨_,(mb.2 q mq).1,fun x mx =>
      ((ray_event_row_iff mb (rows x mx) q).trans (and_iff_right mq)).symm⟩
  refine obs_congr (obs_const sig False) ?_
  exact fun x mx => iff_of_false id fun h => mq (((rows x mx q).mp h).1)

end
end IU11122
