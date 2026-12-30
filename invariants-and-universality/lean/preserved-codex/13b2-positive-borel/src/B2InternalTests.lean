import B2InternalSigma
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

open IU13B.ModelBT IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals
open IU13B.ModelBT.Line.Dyad IU13B.ModelBT.Wadge.Rank

theorem internalContinuous (ct : ∀ U, V.mem U T ↔ CantorOpen V U)
    (p : ContinuousBits V f) : IU13B.ModelBT.Continuous V (C V) T f := by
  refine ⟨p.1,?_⟩
  intro U u
  obtain ⟨A,a⟩ := V.cut (C V) (push f (V.env U))
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 2)) (by int16410)
  have l : Pre V (C V) f U A := by
    intro x
    refine (a _).trans (and_congr_right fun m => ⟨?_,?_⟩)
    · rintro ⟨y,z,v⟩
      exact map_at p.1 z ▸ v
    exact fun v => ⟨_,(p.1.2 _ m).2,v⟩
  refine ⟨A,(ct _).mpr ⟨fun _ m => ((l _).mp m).1,?_⟩,l⟩
  intro x m
  obtain ⟨r,v⟩ := (l _).mp m
  obtain ⟨k,i,h⟩ := ((ct _).mp u).2 _ v
  obtain ⟨b,j,w⟩ := continuous_word p k i
  refine ⟨b,j,fun y n t => (l _).mpr ⟨n,h _ (p.1.2 _ n).1 ?_⟩⟩
  exact w _ _ _ _ r n (p.1.2 _ r).2 (p.1.2 _ n).2 t

theorem tailFits (m : Eventual V V.omega x) : Line.Dyad.Eventually V V.omega x := by
  obtain ⟨n,i,u⟩ := m
  have l : ∀ a, V.mem a V.omega → V.mem n a → (V.mem a x ↔ V.mem n x) :=
    fun a j h => u a j fun q => not_self (V.omega_ord.2.1 _ j _ h _ q)
  refine ⟨n,i,?_⟩
  by_cases v : V.mem n x
  · exact .inl fun _ j h => (l _ j h).mpr v
  exact .inr fun _ j h t => v ((l _ j h).mp t)

end IU13B2.Dyadic.InternalTree.Loom
