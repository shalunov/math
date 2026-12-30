import B2RelativePull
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

theorem eventOnSubspace {𝒯 : V.obj → Prop} (m : V.Map f (C V) X)
    (a : V.sub U X) (u : 𝒯 U)
    (p : ∀ O, 𝒯 O → V.sub O U ∧ localOpen V (fun x => V.mem (V.app f x) O))
    (b : borelOn V U 𝒯 A) : Event V (fun x => V.mem (V.app f x) A) := by
  obtain ⟨B,j⟩ := inverse V (C V) f A
  have y := (pulls_iff m).mp j
  refine ⟨B,⟨fun _ i => ((y _).mp i).1,?_⟩,fun _ i => (y _).trans (and_iff_right i)⟩
  intro S s
  have h : sigmaOn V (C V) S :=
    ⟨s.1,s.2.2.1,s.2.2.2.1,fun _ _ q => s.2.2.2.2 _ _
      ⟨⟨q.1,fun _ i => ⟨s.1 _ (q.2 _ i).1,(q.2 _ i).2⟩⟩,fun _ i => (q.2 _ i).1⟩⟩
  have op (O) (i : 𝒯 O) : Accepts V (C V) f S O := by
    obtain ⟨D,d⟩ := inverse V (C V) f O
    have e := (pulls_iff m).mp d
    refine ⟨D,s.2.1 _ ⟨fun _ n => ((e _).mp n).1,?_⟩,d⟩
    intro x z
    obtain ⟨g,k⟩ := (e _).mp z
    obtain ⟨n,l,r⟩ := (p _ i).2 _ g k
    exact ⟨n,l,fun _ w t => (e _).mpr ⟨w,r _ w t⟩⟩
  obtain ⟨R,r,q⟩ := h.restrictTarget m a (op _ u)
  obtain ⟨D,t,d⟩ := ((q _).mp (b.2 _ r (fun _ i => (q _).mpr ⟨(p _ i).1,op _ i⟩))).2
  have eq := V.laws.ext D B (fun x => (d x).trans (j x).symm)
  exact eq ▸ t

theorem lineModel.pullUnary (h : lineModel V X b Y) (m : ContinuousBits V f)
    (z : borelOn V Y (orderLineOpen V Y) A) :
    Event V (fun t => V.mem (V.app b (V.app f t)) A) := by
  obtain ⟨g,p,q⟩ := joinMaps m.1 h.1.map
  have s := eventOnSubspace p h.sub (h.opens.mp h.open_all) (fun O o =>
    ⟨o.1,fun x i l => by
      change V.mem (V.app g x) O at l
      rw [q _ i] at l
      obtain ⟨k,a,u⟩ := (localWords.continuous m).pull m.1 (h.ordered_open o).2 x i l
      exact ⟨k,a,fun y j w => by change V.mem (V.app g y) O; rw [q _ j]; exact u _ j w⟩⟩) z
  exact s.agree (fun _ i => by rw [q _ i])

end IU13B2.Dyadic.InternalTree.Loom
