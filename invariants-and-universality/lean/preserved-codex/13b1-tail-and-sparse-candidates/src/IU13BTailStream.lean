import IU13BTailReverse

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {π τ : V.obj}

variable {W : ZFCModel.{0}} (e : Inclusion V W)

theorem to_stream (u : V.Map b V.omega A) :
    Transport e (Stream V b G) (Stream W (e.j b) (projected e G)) := by
  refine ⟨fun _ m => m.1,?_⟩
  intro k
  constructor
  · rintro ⟨m,p,i,j⟩
    obtain ⟨k,h,rfl⟩ := (digit e _).mp m
    rw [lift_app e u h] at j
    obtain rfl := e.inj _ _ j
    exact ⟨k,⟨h,i⟩,rfl⟩
  rintro ⟨k,⟨h,i⟩,rfl⟩
  exact ⟨(digit e _).mpr ⟨k,h,rfl⟩,_,i,(lift_app e u h).symm⟩

theorem projected_iff (p : V.obj) : e.j p ∈ projected e G ↔ p ∈ G := by
  exact ⟨fun ⟨_,h,j⟩ => e.inj _ _ j ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem stream_guard (u : V.Map b V.omega A) :
    OnTrace W (e.j π) (e.j d) (e.j r) (e.j X) (e.j Y) (e.j n)
      (Stream W (e.j b) (projected e G)) ↔ OnTrace V π d r X Y n (Stream V b G) := by
  have t := to_stream (G := G) e u
  exact and_congr (t.member _) t.pass

end IU13B1.Tail
