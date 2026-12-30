import B2CopyRead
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

/-- All conditions are on the original stages, before a branch or its
    commuting copy has been chosen. X marks the stages carrying words. -/
structure stagePattern (V : ZFCModel.{0}) (I J L π T R X W d : V.obj) : Prop where
  labels : ∃ A, V.Map W V.omega A
  widths : V.Map d V.omega V.omega
  localLabel : ∀ i, V.mem i V.omega → V.mem (V.app W i) (V.app L i)
  fall : ∀ i j, V.mem i V.omega → V.mem j V.omega → V.atPair I i j →
    ¬V.mem i X → ¬V.mem j X → ∃ f u, V.atPair J (V.ordered i j) f ∧
      V.atPair f (V.app W i) u ∧ V.mem u (V.app L j) ∧ V.mem (V.app W j) u
  level : ∀ i, V.mem i V.omega → V.mem i X →
    ∃ u, atStage V I J L π i u (V.app T (V.app d i)) ∧ V.mem (V.app W i) u
  above : ∀ i j, V.mem i V.omega → V.mem j V.omega → V.atPair I i j → V.mem i X →
    V.mem j X ∧ V.mem (V.app d i) (V.app d j)
  advance : ∀ i j, V.mem i V.omega → V.mem j V.omega → V.atPair I i j → V.mem i X →
    ∃ f u z h, V.atPair J (V.ordered i j) f ∧ V.atPair f (V.app W i) u ∧
      V.mem u (V.app L j) ∧ V.mem z (V.app L j) ∧ atStage V I J L π j h R ∧
      V.mem u z ∧ V.mem (V.app W j) z ∧ V.mem z h

theorem stagePattern.reached (t : stagePattern V I J L π T R X W d)
    (p : copyGameRun V I J L π Q P G) :
    ∃ k, V.mem k V.omega ∧ V.mem (V.app P k) X := by
  classical
  by_contra h
  have no : ∀ i, V.mem i V.omega → ¬V.mem (V.app P i) X :=
    fun i k v => h ⟨i,k,v⟩
  obtain ⟨_,m⟩ := t.labels
  obtain ⟨Y,s⟩ := p.values m t.localLabel V.omega
  have allv : ∀ i, V.mem i V.omega → V.mem (copyValue V P G W i) Y :=
    fun i k => (s _).mpr ⟨i,k,(p.path.2 _ k).1,rfl⟩
  obtain ⟨v,b,u⟩ := V.laws.foundation _ (nonempty_set (allv _ V.laws.infinity.1.1))
  obtain ⟨k,l,_,rfl⟩ := (s _).mp b
  have a := V.laws.infinity.1.2 _ l
  have i := (p.path.2 _ l).1
  have j := (p.path.2 _ a).1
  have c := (V.mem_succ k k).mpr (.inr rfl)
  obtain ⟨f,z,o,e,v,w⟩ := t.fall _ _ i j (p.legal _ _ a c) (no _ l) (no _ a)
  apply u _ _ (allv _ a)
  unfold copyValue
  rw [p.commute _ _ a c _ _ _ o e (t.localLabel _ i) v]
  exact copied_member (p.atomic _ a) (t.localLabel _ j) v w


end IU13B2.Dyadic.InternalTree.Loom
