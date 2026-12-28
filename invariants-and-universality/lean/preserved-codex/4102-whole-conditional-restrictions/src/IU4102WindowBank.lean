import IU4102ShiftTail
import IU4102CrossRow
import IU4102MixtureNear
import IU4102CrossOpen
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


theorem TreeAction.windowBank (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (ij : succ i j) (ka : k ∈ a)
    (per : TreeAction w a L W U) (dw : d ∈ w) (far : Displaced w I z o N d U)
    (one : CrossRow w a L W U k b f)
    (two : i ∈ a → CrossRow w a L W U i b g)
    (three : j ∈ a → CrossRow w a L W U j b h) :
    ∃ T, TreeAction w a L W T ∧ WindowDisplacement w I z o N d k i j b T ∧ BankBelow T U k ∧
      (∀ m n, rel T k m n → val f m n) ∧
      (∀ m n, rel T i m n → val g m n) ∧
      (∀ m n, rel T j m n → val h m n) := by
  obtain ⟨l,jl⟩ := adjunction H j j
  have hl := succOrd (succOrd (succOrd (ordMember trees.height ka) ki) ij) jl
  have il := (jl i).mpr (.inl (succMem ij))
  have kl := hl.1 _ il _ (succMem ki)
  obtain ⟨S,ps,good,low,left,mid,right⟩ := per.patchThree H trees zz tr ki ij jl ka
    (f := f) (g := g) (h := h) (fun _ => ⟨one.per,one.sib⟩)
    (fun ia => ⟨(two ia).per,(two ia).sib⟩) (fun ja => ⟨(three ja).per,(three ja).sib⟩)
  obtain ⟨T,pt,pre,late⟩ := ps.displaceTail H trees num bank hl good dw
  have early : BankBelow T U k := fun r rk m n =>
    (pre _ (hl.1 _ kl _ rk) m n).trans (low _ rk m n)
  have ik : ∀ m n, rel T k m n → val f m n := fun m n h => left _ _ ((pre _ kl m n).mp h)
  have ii : ∀ m n, rel T i m n → val g m n := fun m n h => mid _ _ ((pre _ il m n).mp h)
  have ji : ∀ m n, rel T j m n → val h m n :=
    fun m n e => right _ _ ((pre _ (succMem jl) m n).mp e)
  refine ⟨T,pt,⟨?_,fun m n h => one.far _ _ (ik m n h),
    fun m n h => (two (pt.types h).1).far _ _ (ii m n h)⟩,early,ik,ii,ji⟩
  intro r m n q s t u nk ni nj mn
  by_cases rl : r ∈ l
  · have rk := ((ki r).mp (((ij r).mp (((jl r).mp rl).resolve_right nj)).resolve_right ni)).resolve_right nk
    exact far r m n q s t u ((early _ rk m n).mp mn)
  exact late r m n q s t u rl mn

theorem CrossBanks.asJoint {U₀ U₁ : V}
    (cross : CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁) :
    JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ :=
  ⟨cross.left,cross.right,cross.prefixBank,cross.common,cross.common₀,cross.common₁,
    cross.group₀,cross.group₁,cross.members,cross.members₀,cross.members₁,cross.extra₀,cross.extra₁⟩

#print axioms TreeAction.windowBank
#print axioms CrossBanks.asJoint
end IU4102.Native
