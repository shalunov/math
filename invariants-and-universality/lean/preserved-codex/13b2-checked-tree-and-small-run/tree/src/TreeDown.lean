import TreeFixed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment

structure Settled (W : Stock V) (U X Q S a f B₀ : V.obj) : Prop where
  ops : Operations V U
  tapes : V.mem X U
  reals : Portion V U (C V) X
  second : Portion V U W.Q Q
  stems : StemCode.ValidStems W S
  bank : V.mem S U
  condition : V.mem a U
  valid : Valid V a
  enumeration : V.mem f U
  index : Index V a f
  roster : V.mem B₀ U
  entries : V.sub B₀ W.Q

structure Transfer (W : Stock V) (U X Q S a f B₀ T E : V.obj) : Prop where
  code : Shared V U X S a f B₀ T E
  large : Cross.Failure W a B₀ ↔ ∃ b, Branch V T E b
  small : Slice.FailureIn V U V.omega X Q a B₀ ↔ ∃ b, V.mem b U ∧ Branch V T E b
  reflected : Cross.Failure W a B₀ ↔ Slice.FailureIn V U V.omega X Q a B₀
  certificate : (¬ Slice.FailureIn V U V.omega X Q a B₀) ↔
    ∃ R r, V.mem R U ∧ V.mem r U ∧ Rank V T E R r

theorem transfer (h : Settled W U X Q S a f B₀) : ∃ T E, Transfer W U X Q S a f B₀ T E := by
  obtain ⟨T,E,d⟩ := shared_search h.ops h.tapes h.reals h.stems h.bank h.condition
    h.enumeration h.roster
  have o : Window V U X := ⟨h.ops.toBasis,h.reals⟩
  have l := ambient d.toSearch h.stems h.valid h.entries h.index
  have k := l.trans (reflect_branch o.basis d.states d.edges)
  have m : Slice.FailureIn V U V.omega X Q a B₀ ↔ ∃ b, V.mem b U ∧ Branch V T E b := by
    constructor
    · rintro ⟨s,J,L,x,y,z,w⟩
      exact k.mp ((failure W).mpr ⟨_,_,_,(o.defeat h.second h.condition h.roster x y z).mp w⟩)
    rintro ⟨b,y,z⟩
    exact decode o h.ops.columns h.second h.condition h.roster d.toSearch h.stems
      h.entries h.index y z
  refine ⟨T,E,d,l,m,k.trans m.symm,?_⟩
  rw [m]
  exact ⟨local_rank o.basis d.states d.edges,fun ⟨_,_,_,_,r⟩ ⟨_,_,w⟩ => excludes r w⟩

theorem downward (h : Settled W U X Q S a f B₀) :
    Cross.Failure W a B₀ ↔ Slice.FailureIn V U V.omega X Q a B₀ := by
  obtain ⟨_,_,d⟩ := transfer h
  exact d.reflected

end IU13B2.Dyadic.InternalTree
