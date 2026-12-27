import UniformElements1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {t d W U A x y N V F H B : M.obj}

theorem RegularAt.congr {a b : M.obj → M.obj} (p : RegularAt G d U a) (u : MaxFIP M W U)
    (e : ∀ Y, M.mem Y W → a Y = b Y) : RegularAt G d U b := by
  intro q
  obtain ⟨c,D,h,t⟩ := p q
  exact ⟨c,D,h,fun Y l => by dsimp only; rw [← e _ (u.sub h _ l)]; exact t Y l⟩

theorem BiRegular.inverse (p : BiRegular G d U x) (u : MaxFIP M W U)
    (mx : M.Map x W G.carrier) (e : ∀ Y, M.mem Y W → M.app y Y = G.inverse (M.app x Y)) :
    BiRegular G d U y := by
  refine ⟨p.2.congr G u (fun _ h => (e _ h).symm),p.1.congr G u ?_⟩
  intro Y hy
  rw [e _ hy,inverse_inverse G (mx.2 _ hy).1]

theorem BiRegular.constant (g : LeftGauge G t d) (u : MaxFIP M W U)
    (e : ∀ Y, M.mem Y W → M.app x Y = G.id) : BiRegular G d U x := by
  have p : RegularAt G d U (fun _ => G.id) := by
    intro q
    obtain ⟨b,h⟩ := conjugacy G g G.unit_mem q
    exact ⟨b,W,u.top,fun _ _ => h⟩
  exact ⟨p.congr G u (fun _ h => (e _ h).symm),p.congr G u (fun Y h => by
    rw [e Y h,inverse_identity G])⟩

theorem regular_part (g : LeftGauge G t d) (u : MaxFIP M W U) (a : Pointwise G W A) :
    ∃ D, Pointwise G W D ∧ ∀ x, M.mem x D ↔ M.mem x A ∧ BiRegular G d U x := by
  obtain ⟨Q,q,_⟩ := fractions M
  obtain ⟨D,h⟩ := M.cut A (push G.carrier (push G.id (push G.mul
    (push G.inv (push d (push Q (M.env U)))))))
    (fun s => CodeRegular M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
    (by unfold CodeRegular Control Mult Test; sets16410)
  have b (x) : M.mem x D ↔ M.mem x A ∧ BiRegular G d U x :=
    (h _).trans (and_congr_right (fun hx => regular_iff G u q (a.map _ hx)))
  refine ⟨D,⟨fun _ p => a.map _ ((b _).mp p).1,?_,?_,?_⟩,b⟩
  · obtain ⟨e,he,p⟩ := a.unit
    exact ⟨e,(b _).mpr ⟨he,BiRegular.constant G g u p⟩,p⟩
  · intro x hx
    obtain ⟨c,l⟩ := (b _).mp hx
    obtain ⟨z,hz,e⟩ := a.inverse _ c
    exact ⟨z,(b _).mpr ⟨hz,l.inverse G u (a.map _ c) e⟩,e⟩
  · intro x y hx hy
    obtain ⟨c,l⟩ := (b _).mp hx
    obtain ⟨k,n⟩ := (b _).mp hy
    obtain ⟨z,hz,e⟩ := a.product _ _ c k
    exact ⟨z,(b _).mpr ⟨hz,l.product G n u (a.map _ c) (a.map _ k) e⟩,e⟩

def Axes (M : ZFCModel.{0}) (W N A : M.obj) :=
  ∀ z, M.mem z N → ∃ x, M.mem x A ∧ ∀ Y, M.mem Y W → M.app x Y = M.app Y z

theorem regular_carrier (g : LeftGauge G t d) (a : GroupWitness G d V B F N W U)
    (m : FrameModel M G.carrier V F N W U H) :
    ∃ D, Pointwise G W D ∧ M.AtMost D M.K ∧ Axes M W N D ∧
      ∀ x, M.mem x D → BiRegular G d U x := by
  obtain ⟨E,v,size⟩ := m.values
  have p := frame_algebra G a m v
  have u := a.witness.ultra
  obtain ⟨D,b,r⟩ := regular_part G g u p
  refine ⟨D,b,ZFCModel.trans (sub_bound (fun _ h => ((r _).mp h).1)) size,?_,
    fun _ h => ((r _).mp h).2⟩
  intro z hz
  obtain ⟨x,hx,t⟩ := m.coordinate v hz
  refine ⟨x,(r _).mpr ⟨hx,?_,?_⟩,t⟩
  · intro q
    obtain ⟨c,_,L,l,s⟩ := a.both_moduli G g hz q
    exact ⟨c,L,l,fun Y h => by dsimp only; rw [t Y (u.sub l _ h)]; exact (s _ h).1⟩
  · intro q
    obtain ⟨_,c,L,l,s⟩ := a.both_moduli G g hz q
    exact ⟨c,L,l,fun Y h => by dsimp only; rw [t Y (u.sub l _ h)]; exact (s _ h).2⟩

end IU1796.History
