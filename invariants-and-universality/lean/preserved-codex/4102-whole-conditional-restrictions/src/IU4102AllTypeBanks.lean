import IU4102OneType
import IU4102BoardBatch
import IU4102GlobalAgreement

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

open IU4101Fusion IU4101LookupPoolAlignment IU4101Chart
variable {θ F₀ t u S J U D D₀ : M.obj}

/-- A single bank for both possibilities of a finite flag. -/
theorem joinFlagBanks (Q : Prop → M.obj → Prop)
    (each : ∀ flag : Prop, ∃ G, Tests M M.omega M.empty G ∧
      ∀ P, RawGoodSections M M.omega G P → Q flag P) :
    ∃ G, Tests M M.omega M.empty G ∧ ∀ P, RawGoodSections M M.omega G P →
      ∀ flag : Prop, Q flag P := by
  obtain ⟨_,t₀,h₀⟩ := each False
  obtain ⟨_,t₁,h₁⟩ := each True
  obtain ⟨G,tg,_,_,split⟩ := interleaveBoardTests t₀ t₁
  refine ⟨G,tg,?_⟩
  intro P gp flag
  obtain ⟨l,r⟩ := split P gp
  by_cases a : flag
  · rw [propext (iff_true_intro a)]
    exact h₁ P r
  rw [propext (iff_false_intro a)]
  exact h₀ P l

def GuardedTypes (s : Setting M) (I z o N₀ F₀ t J P : M.obj) : Prop :=
  ∀ priv local₀ local₁ : Prop, ∀ k, M.mem k s.P.a →
    TypeBank s.P.a s.L s.W s.P.X I z o N₀ F₀ t J s.z k P priv local₀ local₁

theorem PhysicalFamily.allTypeBanks (s : Setting M) (ad : IU4102.AD M.omega)
    (ht : IU4102.ord θ) (ls : IU4101.MapList s.P.X s.J s.P.a θ F₀)
    (phy : PhysicalFamily M.omega s.P.a s.L s.W s.P.X s.P.O s.J s.B s.E θ F₀
      t I z o e N₀ h u v T S J U D) :
    ∃ G, Tests M M.omega M.empty G ∧ ∀ P, RawGoodSections M M.omega G P →
      GuardedTypes s I z o N₀ F₀ t J P := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have H := s.P.H
  unfold GuardedTypes
  apply joinFlagBanks
  intro priv
  apply joinFlagBanks
  intro local₀
  apply joinFlagBanks
  intro local₁
  refine countableBoardsOn ad ⟨s.P.I,s.P.index,s.P.one⟩
    (fun k P => TypeBank s.P.a s.L s.W s.P.X I z o N₀ F₀ t J s.z k P priv local₀ local₁)
    (fun dk dp => typeBankCode _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dk dp) ?_
  intro k ka
  obtain ⟨i,j,c₀,c₁,p₀,p₁,q₀,q₁,e₀,e₁,_,_,ki,ij,_,wing,mid,_⟩ :=
    s.trees.pairSpaces H ad s.P.X k priv True local₀ local₁ (.inr trivial)
  obtain ⟨V₀,V₁,full,A,neg⟩ := phy.typedNegative H s.trees s.zero s.allocation diag s.tower
    ad ht ls ka ki ij wing mid
  obtain ⟨_,_,lay⟩ := bottomLayout H wing.common mid.common
  obtain ⟨G,tg,pins⟩ := full.pins H s.P.hw s.trees.height phy.numbering phy.bank phy.chart
    ka ki ij s.zero s.za lay neg.1
  exact ⟨G,tg,fun P good => ⟨i,j,c₀,c₁,p₀,p₁,q₀,q₁,e₀,e₁,V₀,V₁,A,ki,ij,wing,mid,full,neg,
    pins _ good⟩⟩

#print axioms joinFlagBanks
#print axioms PhysicalFamily.allTypeBanks
end IU4102.Native
