import IU4101SyncProjection
import IU4101InternalGroundTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101ChartLift IU4101CodedForce IU4101ADRecoding
open IU4102 IU4103 IU4101InternalCollapse
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
noncomputable section
set_option maxHeartbeats 3000000

variable {P Q W G J K p₀ q₀ z₀ : M.obj}

theorem meet_schedule (H : ZF M.obj) (ac : IU4101.ChoiceInside M.obj) (hw : omega M.omega)
    {R : Test M} (fr : Frame P G) (pp : p₀ ∈ P) (r : Schedule P G R) :
    ∃ X, DirectedFilter P G X ∧ p₀ ∈ X ∧ Hits X R := by
  obtain ⟨D,dg,dr⟩ := table r
  obtain ⟨X,xf,px,hit⟩ := countable_filter H ac hw fr pp dg (fun i d id' => (dr i d id').1)
  refine ⟨X,xf,px,fun n => ?_⟩
  obtain ⟨d,nd⟩ := total dg n.ok
  obtain ⟨p,fx,pd⟩ := hit _ _ nd
  exact ⟨p,fx,by simpa only [asN_v] using (dr _ _ nd).2 _ pd⟩

theorem meet_square (H : ZF M.obj) (ac : IU4101.ChoiceInside M.obj) (hw : omega M.omega)
    {R S : Test M} {A B : BiTest M} {Extra : Test M}
    (d : Square P Q G J W K) (pp : p₀ ∈ P) (qq : q₀ ∈ Q) (zpq : pair z₀ p₀ q₀)
    (r : Schedule P G R) (s : Schedule Q J S)
    (a : Paired P Q A) (b : Paired Q P B) (extra : Schedule W K Extra) :
    ∃ Z X Y, DirectedFilter W K Z ∧ z₀ ∈ Z ∧ Projects Z X Y ∧
      DirectedFilter P G X ∧ p₀ ∈ X ∧ Hits X R ∧
      DirectedFilter Q J Y ∧ q₀ ∈ Y ∧ Hits Y S ∧
      BothHit X Y A ∧ BothHit Y X B ∧ Hits Z Extra := by
  have l := (first r Q (fun p u h => ((d.left p u).mp h).2.2)).schedule d.prod d.order
  have t := (first s P (fun q u h => ((d.right q u).mp h).2.2)).flip.schedule d.prod d.order
  have sched := ((l.combine t).combine
    ((a.schedule d.prod d.order).combine (b.flip.schedule d.prod d.order))).combine extra
  obtain ⟨Z,zf,zZ,hit⟩ := meet_schedule H ac hw d.frame
    ((d.prod z₀).mpr ⟨p₀,q₀,pp,qq,zpq⟩) sched
  obtain ⟨X,Y,pr,xf,yf⟩ := project H d zf
  obtain ⟨both,ex⟩ := split_hits hit
  obtain ⟨single,joint⟩ := split_hits both
  obtain ⟨hx,hy⟩ := split_hits single
  obtain ⟨ha,hb⟩ := split_hits joint
  exact ⟨Z,X,Y,zf,zZ,pr,xf,(pr.1 p₀).mpr ⟨z₀,q₀,zZ,zpq⟩,left_hit pr hx,
    yf,(pr.2 q₀).mpr ⟨z₀,p₀,zZ,zpq⟩,right_hit pr hy,paired_hit pr ha,reverse_hit pr hb,ex⟩

end
end IU4101Sync
