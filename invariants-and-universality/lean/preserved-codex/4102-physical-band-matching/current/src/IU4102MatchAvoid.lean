import IU4102MatchBaseType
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

variable {P' : V}

theorem OpenTypedChart.slot (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k) (ki : succ k i) (ij : succ i j) (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (tw : t ∈ w) (read : ∀ r, r ∈ A ↔ maps r w w ∧ AvoidsSlot w V₀ k t x r) :
    RealOpen w A ∧ RealDense w A := by
  constructor
  · intro r ra
    obtain ⟨gr,Y,y,ry,ty',n,nw,ne⟩ := (read r).mp ra
    obtain ⟨l,pos⟩ := bank.position H hw num ka tw nw
    obtain ⟨b,bw,lb⟩ := hw.1.2 _ (pos.extent bank).1
    obtain ⟨Z,rz⟩ := total full.graphs.2 gr
    refine ⟨b,bw,?_⟩
    intro s gs rs
    obtain ⟨D,sd⟩ := total full.graphs.1 gs
    obtain ⟨T,st⟩ := total full.graphs.2 gs
    obtain ⟨q,tq⟩ := ((chart.space D).mp (typed full.graphs.1 sd).2).cellAt ka tw
    have near := (full.keep _ _ _ _ _ _ _ ry rz sd st bw rs).1
    have eq := (near _ _ _ _ _ _ (succMem lb) pos ty' tq).1
    exact (read s).mpr ⟨gs,D,q,sd,tq,n,nw,fun h' => ne (eq.trans h')⟩
  intro r b gr bw
  obtain ⟨n,nw,bound⟩ := slotBound H hw num bank bw
  obtain ⟨v,vw,opp⟩ := oppositeNat hw (ColumnZero k x n)
  obtain ⟨D,rd⟩ := total full.graphs.1 gr
  obtain ⟨T,rt⟩ := total full.graphs.2 gr
  obtain ⟨dx,tx,ok⟩ := (full.exactRange D T).mp ⟨r,rd,rt⟩
  obtain ⟨Y,yx,near₀,left⟩ := chart.editBase H hw num bank dx ka vw nw bound
  obtain ⟨Z,zx,near₁,right'⟩ := chart.editBase H hw num bank tx ka vw nw bound
  have good := left.pair H zk ka ki ij wing mid right' ok
  obtain ⟨s,gs,eq,sy,_⟩ := full.reopen _ _ _ _ _ _ rd rt yx zx good bw near₀ near₁
  obtain ⟨y,ty'⟩ := left.edited.cellAt ka tw
  exact ⟨s,gs,eq,(read s).mpr ⟨gs,Y,y,sy,ty',n,nw,
    fun h => opp ((left.setBit _ _ ty').symm.trans h)⟩⟩

end IU4102.Native
