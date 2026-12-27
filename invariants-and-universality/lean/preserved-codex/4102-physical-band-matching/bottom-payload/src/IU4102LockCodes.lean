import IU4102LockStrip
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



def FitStrip (w a L W k b h : V) : Prop :=
  maps h b w ∧ ∃ U, graph U (el a) (SlotPermutation w) ∧ BankParentLaw w a L W U ∧ SendsPrefix U k h

def actBankF (w a U : Nat) : F :=
  both (.all (.imp (.mem 0 (U+1)) (ex (ex (both (.mem 1 (a+3))
    (both (permutationF (w+3) 0) (pairF 2 1 0)))))))
    (.all (.imp (.mem 0 (a+1)) (totalF (U+1) 0)))

theorem actBankS (ρ : Nat → V) (w a U : Nat) :
    sat (actBankF w a U) ρ ↔ graph (ρ U) (el (ρ a)) (SlotPermutation (ρ w)) := by
  simp only [actBankF,sat,exS,andS,pairS,permutationS,totalS,push,graph,el]

def fitStripF (w a L W k b h : Nat) : F :=
  both (mapsF h b w) (ex (both (actBankF (w+1) (a+1) 0)
    (both (bankParentLawF (w+1) (a+1) (L+1) (W+1) 0)
      (.all (.all (.imp (valF (h+3) 1 0) (relF 2 (k+3) 0 1)))))))

theorem fitStripS (ρ : Nat → V) (w a L W k b h : Nat) :
    sat (fitStripF w a L W k b h) ρ ↔ FitStrip (ρ w) (ρ a) (ρ L) (ρ W) (ρ k) (ρ b) (ρ h) := by
  simp only [fitStripF,FitStrip,andS,mapsS,exS,actBankS,bankParentLawS,sat,valS,relS,push,SendsPrefix]

theorem TreeAction.stripHistory (H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W U) (ka : k ∈ a) (bw : b ∈ w) :
    ∃ h, FitStrip w a L W k b h ∧ SendsPrefix U k h := by
  obtain ⟨R,act,back⟩ := per.inverse H
  obtain ⟨σ,ks⟩ := total act.family ka
  obtain ⟨h,pre⟩ := pastExists H σ b
  have gh := pastMaps (typed act.family ks).2.1 ((omegaOrd H trees.nats).1 b bw) pre
  have send : SendsPrefix U k h := fun l m lm =>
    (back _ _ _).mp ⟨σ,ks,((valPast pre).mp lm).2⟩
  exact ⟨h,⟨gh,U,per.family,per.parent,send⟩,send⟩

theorem LiftGraph.spliceStrip (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (zk : void k) (mask : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j)
    (act : TreeAction w a L W U) (send : SendsPrefix U k h)
    (lift' : LiftGraph w I z o N L W U g) (xr : val g x r) (gh : maps h b w) :
    CopyStrip w I z o N k b h x y t ↔ FixedHead w r M y t := by
  constructor
  · intro cp
    refine ⟨cp.1,?_⟩
    intro j v
    by_cases jm : j ∈ M
    · obtain ⟨l,n,lb,jl⟩ := (mask j).mp jm
      obtain ⟨m,lm⟩ := total gh lb
      obtain ⟨d,dm⟩ := bank.position H trees.nats num (jl.extent bank).2.1 (typed gh lm).2 jl.1
      have eq := (cp.2.2 _ _ _ _ _ v lb lm jl dm).trans
        (lift'.stripRead H trees num bank ki ia zk act send xr lm jl dm v).symm
      exact eq.trans ⟨fun rv => .inl ⟨jm,rv⟩,fun e' => (e'.resolve_right fun r' => r'.1 jm).2⟩
    exact (cp.2.1 j (fun h' => jm ((mask j).mpr h')) v).trans
      ⟨fun yv => .inr ⟨jm,yv⟩,fun e' => (e'.resolve_left fun r' => jm r'.1).2⟩
  intro join
  refine ⟨join.1,fun j ne => join.tail (fun h' => ne ((mask j).mp h')),?_⟩
  intro l m n j d v lb lm jl dm
  exact (join.head j v ((mask j).mpr ⟨l,n,lb,jl⟩)).symm.trans
    (lift'.stripRead H trees num bank ki ia zk act send xr lm jl dm v)


end IU4102.Native
