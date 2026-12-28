import IU4102MixtureNear
import IU4102MatchOpen
import IU4102IncidentCoordinates
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N L W e X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ d S b B
  S₀ S₁ D E Y A T Z U U₀ U₁ D₀ D₁ E₀ E₁ Y₀ Y₁ r m n x : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

/-- The same bound works for every pair of cylinders of this length. -/
theorem OpenTypedChart.displacedCylinders (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₁ local₁)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (dw : d ∈ w) :
    ∃ B, B ∈ w ∧ ∀ U₀ U₁,
      JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁ →
      WindowDisplacement w I z o N d k i j B U₀ →
      WindowDisplacement w I z o N d k i j B U₁ →
      ∀ s t, maps s w w → maps t w w →
        ∃ s' t' Y₀ Y₁ Z₀ Z₁, SameWord s s' d ∧ SameWord t t' d ∧
          val V₀ s' Y₀ ∧ val V₁ s' Y₁ ∧ val V₀ t' Z₀ ∧ val V₁ t' Z₁ ∧
          DiagramMove w a L W U₀ Y₀ Z₀ ∧ DiagramMove w a L W U₁ Y₁ Z₁ := by
  obtain ⟨b,bw,bd⟩ := slotBound H trees.nats num bank dw
  obtain ⟨B,S₀,S₁,Bw,b₀,b₁,s₀,s₁,same⟩ := matchedMasks H trees.nats bw wing.common mid.common
  refine ⟨B,Bw,?_⟩
  intro U₀ U₁ joint far₀ far₁ s t gs gt
  obtain ⟨D₀,sd₀⟩ := total full.graphs.1 gs
  obtain ⟨D₁,sd₁⟩ := total full.graphs.2 gs
  obtain ⟨T₀,tt₀⟩ := total full.graphs.1 gt
  obtain ⟨T₁,tt₁⟩ := total full.graphs.2 gt
  obtain ⟨xd₀,xd₁,src⟩ := (full.exactRange _ _).mp ⟨s,sd₀,sd₁⟩
  obtain ⟨xt₀,xt₁,tgt⟩ := (full.exactRange _ _).mp ⟨t,tt₀,tt₁⟩
  have rd₀ := (chart.space _).mp xd₀
  have rd₁ := (chart.space _).mp xd₁
  have rt₀ := (chart.space _).mp xt₀
  have rt₁ := (chart.space _).mp xt₁
  obtain ⟨U₂,U₃,inv,rev₀,rev₁⟩ := joint.inverse H
  obtain ⟨E₀,re₀,eq₀⟩ := inv.left.diagram H trees rt₀
  obtain ⟨E₁,re₁,eq₁⟩ := inv.right.diagram H trees rt₁
  have back₀ := (eq₀ E₀).mpr rfl
  have back₁ := (eq₁ E₁).mpr rfl
  have u₀ : DiagramMove w a L W U₀ E₀ T₀ :=
    ⟨joint.left,re₀,rt₀,inv.left.diagramReverse H joint.left
      (fun r m n => (rev₀ r n m).symm) trees rt₀ re₀ back₀⟩
  have u₁ : DiagramMove w a L W U₁ E₁ T₁ :=
    ⟨joint.right,re₁,rt₁,inv.right.diagramReverse H joint.right
      (fun r m n => (rev₁ r n m).symm) trees rt₁ re₁ back₁⟩
  have back := inv.transport H trees ka ki ij wing mid ⟨inv.left,rt₀,re₀,back₀⟩
    ⟨inv.right,rt₁,re₁,back₁⟩ tgt
  obtain ⟨Y₀,mix₀⟩ := slotMixture H ki ij rd₀ re₀ I z o N d S₀ b
  obtain ⟨Y₁,mix₁⟩ := slotMixture H ki ij rd₁ re₁ I z o N d S₁ b
  have source := mix₀.typedPair H trees.height ka ki ij mix₁ same src back
  obtain ⟨Z₀,rz₀,read₀⟩ := joint.left.diagram H trees mix₀.raw
  obtain ⟨Z₁,rz₁,read₁⟩ := joint.right.diagram H trees mix₁.raw
  have v₀ : DiagramMove w a L W U₀ Y₀ Z₀ := ⟨joint.left,mix₀.raw,rz₀,(read₀ _).mpr rfl⟩
  have v₁ : DiagramMove w a L W U₁ Y₁ Z₁ := ⟨joint.right,mix₁.raw,rz₁,(read₁ _).mpr rfl⟩
  have target := joint.transport H trees ka ki ij wing mid v₀ v₁ source
  obtain ⟨s',_,ss',sy₀,sy₁⟩ := full.reopen _ _ _ _ _ _ sd₀ sd₁
    ((chart.space _).mpr mix₀.raw) ((chart.space _).mpr mix₁.raw) source dw
    (mix₀.near bank ki ij rd₀ bd b₀) (mix₁.near bank ki ij rd₁ bd b₁)
  obtain ⟨t',_,tt',tz₀,tz₁⟩ := full.reopen _ _ _ _ _ _ tt₀ tt₁
    ((chart.space _).mpr rz₀) ((chart.space _).mpr rz₁) target dw
    (mix₀.movedNear H trees bank ki ij bd b₀ s₀ far₀ u₀ v₀)
    (mix₁.movedNear H trees bank ki ij bd b₁ s₁ far₁ u₁ v₁)
  exact ⟨s',t',Y₀,Y₁,Z₀,Z₁,ss',tt',sy₀,sy₁,tz₀,tz₁,v₀,v₁⟩

#print axioms OpenTypedChart.displacedCylinders
end IU4102.Native
