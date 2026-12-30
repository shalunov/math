import B2JointVerdict
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {W₀ : V.obj} {𝒯 : V.obj → Prop}

theorem sigmaOn.restrictTarget (h : sigmaOn V X W)
    (m : V.Map f X Y) (a : V.sub U Y) (l : Accepts V X f W U) :
    ∃ R, sigmaOn V U R ∧ ∀ B, V.mem B R ↔ V.sub B U ∧ Accepts V X f W B := by
  obtain ⟨R,r⟩ := V.cut (V.power U) (push X (push f (V.env W)))
    (fun s => Accepts V (s 1) (s 2) (s 3) (s 0)) (by unfold Accepts Pulls; int16410)
  have e (B) : V.mem B R ↔ V.sub B U ∧ Accepts V X f W B :=
    (r _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  refine ⟨R,⟨fun _ i => ((r _).mp i).1,?_,?_,?_⟩,e⟩
  · intro B D j z
    obtain ⟨_,K,o,p⟩ := (e _).mp j
    obtain ⟨A,b,v⟩ := l
    obtain ⟨L,d⟩ := inverse V X f D
    obtain ⟨T,q⟩ := V.cut X (V.env K) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
    refine (e _).mpr ⟨fun _ y => ((z _).mp y).1,L,h.meet _ T L b (h.complement _ _ o q) ?_,d⟩
    intro x
    rw [(pulls_iff m).mp d,z,(pulls_iff m).mp v,q]
    change _ ↔ (_ ∧ _) ∧ V.mem x X ∧ ¬ V.mem x K
    rw [(pulls_iff m).mp p]
    tauto
  · intro B D L j k z
    obtain ⟨u,_,o,p⟩ := (e _).mp j
    obtain ⟨_,_,o',p'⟩ := (e _).mp k
    obtain ⟨T,d⟩ := inverse V X f L
    refine (e _).mpr ⟨fun _ y => u _ ((z _).mp y).1,T,h.meet _ _ T o o' ?_,d⟩
    intro x
    rw [(pulls_iff m).mp d,z,(pulls_iff m).mp p,(pulls_iff m).mp p']
    tauto
  intro F L j z
  have w : V.Map F V.omega (V.power Y) := by
    refine ⟨j.1,fun _ i => ⟨(V.laws.power_spec _ _).mpr ?_,(j.2 _ i).2⟩⟩
    exact fun _ y => a _ (((e _).mp (j.2 _ i).1).1 _ y)
  refine (e _).mpr ⟨?_,h.gathered m w (fun _ i => ((e _).mp (j.2 _ i).1).2) z⟩
  intro x p
  obtain ⟨_,i,v⟩ := (z _).mp p
  exact ((e _).mp (j.2 _ i).1).1 _ v

end IU13B2.Dyadic.InternalTree.Loom
