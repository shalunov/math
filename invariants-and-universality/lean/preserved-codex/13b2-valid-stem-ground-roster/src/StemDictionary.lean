import StemProbes
/-! Fixed in the ground model, a dictionary injects the actual second
carrier into the Cantor space. The grid injects pairs of indices into omega. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {T W B Q π f : V.obj}

def Observed (V : ZFCModel.{0}) (zero B q d : V.obj) :=
  ∀ z, V.mem z d ↔ V.mem z B ∧ Probe V zero q z

theorem observed_code {A : Stock V} (v : ValidStems A T) (w : Words V W)
    (p : Probes V T W B) : V.AtMost A.Q (V.power B) := by
  obtain ⟨R,r⟩ := V.relate A.Q (V.power B) (push V.empty (V.env B))
    (fun s => Observed V (s 2) (s 3) (s 0) (s 1))
    (by unfold Observed; repeat first | apply dProbe | apply D.atom | apply D.both | apply D.iff | apply D.every)
  change V.Rel A.Q (V.power B) R (Observed V V.empty B) at r
  refine disjoint_codes r ?_ ?_
  · intro q _
    obtain ⟨d,h⟩ := V.cut B (push V.empty (V.env q))
      (fun s => Probe V (s 1) (s 2) (s 0)) (by apply dProbe)
    exact ⟨d,(V.laws.power_spec _ _).mpr (fun _ a => ((h _).mp a).1),h⟩
  · intro q t d h k _ a b
    obtain ⟨s,H,j,rfl⟩ := split_stock A h
    obtain ⟨u,K,l,rfl⟩ := split_stock A k
    refine distinguish j l v w p ?_
    intro z hz
    exact ⟨fun c => ((b _).mp ((a _).mpr ⟨hz,c⟩)).2,
      fun c => ((a _).mp ((b _).mpr ⟨hz,c⟩)).2⟩

theorem carrier_code (A : Stock V) : V.AtMost A.Q (C V) := by
  obtain ⟨T,t⟩ := valid_stems_exist A
  obtain ⟨W,w,c⟩ := words V
  obtain ⟨B,b,l⟩ := probes_exist (stems_count t) c
  exact trans (observed_code t w b) (power_mono l)

def Grid (V : ZFCModel.{0}) (π : V.obj) :=
  ∃ T, V.Product V.omega V.omega T ∧ V.Map π T V.omega ∧ V.InjOn π T

def Book (V : ZFCModel.{0}) (Q π f : V.obj) :=
  Grid V π ∧ V.Map f Q (C V) ∧ V.InjOn f Q

theorem book_exists (A : Stock V) : ∃ π f, Book V A.Q π f := by
  obtain ⟨T,h⟩ := V.cartesian V.omega V.omega
  obtain ⟨π,m,i⟩ := V.omega_square h
  obtain ⟨f,p⟩ := carrier_code A
  exact ⟨π,f,⟨T,h,m,i⟩,p⟩

end IU13B2.Dyadic.StemCode
