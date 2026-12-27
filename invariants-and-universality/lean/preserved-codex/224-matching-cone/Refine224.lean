import FiniteTests224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}

open IU224 (Action Preserves orbits orbit Layout passes dist UF)
theorem sample_valid (hb : IU222FO.Rows M J b) (hr : IU222FO.Rows M J r) (H : M.obj) :
    M.mem (IU224.sample M J H b r) (orbits M J H) :=
  (IU224.orbits_mem _ _ _).mpr ⟨_,IU224.draw_maps _ _ (raw.mp hb) (raw.mp hr),rfl⟩

theorem dist_read (ad : AD M) (z : ZeroOne M) (cj : CountableIn M J)
    (lj : Layout M J d) (hE : M.sub E (orbits M J H)) (b : M.obj) :
    IU863.AE (fun x : Real M => M.mem (IU224.sample M J H b (IU224.rows M J d x.v)) E) ↔
      Typical M J (fun r => M.mem (IU224.sample M J H b r) E) := by
  have l := IU224.dist_mem J H b d E
  rw [← law_eq ad z cj lj,law_mem,and_iff_right hE,and_iff_right hE] at l
  exact l.symm

theorem refinement (ad : AD M) (z : ZeroOne M) (cj : CountableIn M J)
    (act : Action M J H) (hb : IU222FO.Rows M J b) (p : Preserves M J H b)
    (hE : M.sub E (orbits M J H))
    (h : Typical M J (fun r => M.mem (IU224.sample M J H b r) E)) :
    ∃ S, IU224.Tests M J S ∧
      Typical M J (fun r => passes M S (IU224.sample M J H b r)) ∧
      ∀ o, M.mem o (orbits M J H) → passes M S o → M.mem o E := by
  have full : Typical M J (fun r => M.mem (draw M J b r) (M.sUnion E)) := by
    apply h.imp
    intro r hr a
    apply (M.union_spec _ _).mpr
    refine ⟨_,a,(IU224.rep_iff act (sample_valid hb hr H) _).mpr
      ⟨degMap.mp (draw_degrees _ _ _ _),?_⟩⟩
    rw [IU224.sample,sameDraw hb hr]
  obtain ⟨K,c⟩ := compact_tests ad cj full
  obtain ⟨S,s,a⟩ := coded_tests cj K b H
  refine ⟨S,s,(tests (fair ad z) cj act hb p (I:=J) (fun _ hi => hi) K).imp
    (fun r hr t => (a _ (sample_valid hb hr H)).mpr
      (fun y hy F hF i hi => t F hF i hi y hy)),?_⟩
  intro o ho pass
  obtain ⟨y,dy,u⟩ := (IU224.orbits_mem _ _ _).mp ho
  have hy := (IU224.rep_iff act ho y).mpr ⟨dy,u.symm⟩
  obtain ⟨x,hx,hxy⟩ := (M.union_spec _ _).mp (c y (degMap.mpr dy) ((a _ ho).mp pass y hy))
  rw [u,((IU224.rep_iff act (hE x hx) y).mp hxy).2]
  exact hx

theorem decide_orbit (z : ZeroOne M) (cj : CountableIn M J)
    (hb : IU222FO.Rows M J b) (H E : M.obj) :
    Typical M J (fun r => M.mem (IU224.sample M J H b r) E) ∨
    Typical M J (fun r => ¬M.mem (IU224.sample M J H b r) E) := by
  rcases z cj (fun r => M.mem (IU224.sample M J H b r) E)
    ((IU224.orbitV _ _ (IU224.drawV _ _ (V.root M))).mem (V.const E)) (by
      intro r t hr ht a
      rw [IU224.sample,IU224.sample,sameDraw hb hr,sameDraw hb ht,flip_draw a]) with u|u
  · exact .inl u
  exact .inr (Null.subset u (fun _ _ => not_not.mp))

end Joined224
