import IU4102NeighborDemand
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}



theorem PulledBits.lower (H : ZF V) (hw : omega w) (old : TreeAction w a L W U)
    (move : DiagramMove w a L W U' D Y)
    (pull : PulledBits U k d h b u) (down : ReadsDown D i m b u)
    (ki : succ k i) (mt : rel U' i m t) (before : BankBelow U U' i)
    (wd : d ∈ w) (ka : k ∈ a) : ReadsDown Y i t d h := by
  intro n x nd nx
  obtain ⟨l,ln⟩ := old.ontoAt ka ((omegaOrd H hw).1 d wd n nd)
  obtain ⟨lb,lx⟩ := pull l n x ln nd nx
  exact (move.link H ki mt ((before k (succMem ki) l n).mp ln)).symm.trans (down l x lb lx)

/-- A prescribed free target slot can be filled from an arbitrarily
fresh class in the source. All lower bits in the requested segment
and every upper bit at an already assigned neighbour are realized. -/
def CanChangeRow (w a L W i j D p S U : V) : Prop :=
  ∀ t b d h g, t ∈ w → ¬ MarkedTarget S U i t → b ∈ w → d ∈ w → maps h w w → maps g w w →
    ∃ U' m r, Revision w a L W i S U U' ∧ rel U' i m t ∧ m ∉ b ∧ val p m r ∧ r ∉ b ∧
      ∀ Y, DiagramMove w a L W U' D Y →
        ReadsDown Y i t d h ∧ (j ∈ a → MarkedUp Y j t S U d g)

theorem OuterTrials.change (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (old : TreeAction w a L W U) (marks : MarkBank w a L W S)
    (trial : OuterTrials w a L W i j D p) : CanChangeRow w a L W i j D p S U := by
  intro t b d h g tw free bw dw gh gg
  obtain ⟨n,nt⟩ := old.ontoAt ia tw
  obtain ⟨l,lw,bnd⟩ := marks.2
  obtain ⟨B,bw',bb,lb⟩ := jointLength H trees.nats bw lw
  obtain ⟨c,u,v,cw,gu,gv,p₀,p₁⟩ := old.neighbors H trees.nats k j dw gh gg
  obtain ⟨m,r,mw,mb,sib,mr,rb,down,up⟩ :=
    trial n B c u v (old.types nt).2.1 bw' cw gu gv
  obtain ⟨U',act,mt,keep,before⟩ := old.reassign H trees marks.1 nt mw sib.symm
    (fun sm => mb (lb _ (bnd i m sm))) (fun sn => free ⟨n,sn,nt⟩)
  refine ⟨U',m,r,⟨act,keep,before⟩,mt,fun bad => mb (bb _ bad),mr,fun bad => rb (bb _ bad),?_⟩
  intro Y move
  exact ⟨p₀.lower H trees.nats old move down ki mt before dw (trees.height.1 i ia k (succMem ki)),
    fun ja => p₁.upper H move (up ja) ij mt keep⟩

theorem Revision.weaken (act : Revision w a L W i S U U') (ki : sub k i) :
    Revision w a L W k S U U' :=
  ⟨act.per,act.keep,fun j jk => act.before j (ki _ jk)⟩

end IU4102.Native
