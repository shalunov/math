import IU4102FusionAvoidance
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



theorem ThreeTestObstruction.strengthen
    (ob : ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁)
    (tests : RealTests w D') (strong : ∀ x, Passes w D' x → Passes w D x) :
    ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D' priv₀ priv₁ := by
  refine ⟨ob.comparison,ob.projections,tests,
    fun x gx px => ob.miss x gx (strong x px),?_⟩
  intro H₀ H₁ H₂ a₀ a₁ a₂
  obtain ⟨x,d,win,read⟩ := ob.refine H₀ H₁ H₂ a₀ a₁ a₂
  refine ⟨x,d,win,?_⟩
  intro S₀ S₁ S₂ g₀ g₁ g₂ y l gy lw xy dl
  obtain ⟨r,x₀,x₁,x₂,s₀,s₁,s₂,gr,yr,ps,p₀',p₁',p₂',cols,rx,ry,rz,rs,rt,ru,match',sp,
    h₀,h₁,h₂,miss,no⟩ := read S₀ S₁ S₂ g₀ g₁ g₂ y l gy lw xy dl
  refine ⟨r,x₀,x₁,x₂,s₀,s₁,s₂,gr,yr,ps,p₀',p₁',p₂',cols,rx,ry,rz,rs,rt,ru,match',sp,
    h₀,h₁,h₂,fun l' r' h' => miss l' r' (strong _ h'),?_⟩
  intro V₀ V₁ V₂ V₃ U₀ U₁ p q' gu gv hu hv reach
  obtain ⟨hL,hR,s,u,v,gs,pass,su,sv,lu,rv⟩ := reach
  exact no _ _ _ _ _ _ p q' gu gv hu hv ⟨hL,hR,s,u,v,gs,strong _ pass,su,sv,lu,rv⟩

theorem SplitTests.strengthen (H : ZF V) (ki : succ k i) (ia : i ∈ a)
    (original : SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D) (tests : RealTests w D') (strong : ∀ x, Passes w D' x → Passes w D x) :
    SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D' := by
  refine ⟨tests,fun x gx px => original.independent x gx (strong x px),?_,?_⟩
  · intro i' j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ a₄ a₅
        comp D₀ D₁ D₂ seed
    obtain ⟨f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,charts,ob⟩ :=
      original.everySeed i' j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ a₄ a₅
        comp D₀ D₁ D₂ seed
    exact ⟨f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,charts,ob.strengthen tests strong⟩
  intro last
  exact (noSelfMem H a (succEq H ki last ▸ ia)).elim


theorem OuterPayload.different (H : ZF V) (hw : omega w)
    (trials : OuterPayload w a L W k i D₀) (raw : RawAddressData w a D₀)
    (ka : k ∈ a) (tw : t ∈ w) :
    ∃ m x y, m ∈ w ∧ m ≠ t ∧ Siblings w a L W k t m ∧ rel D₀ k t y ∧ rel D₀ k m x ∧
      DiffersAt w k y x := by
  obtain ⟨y,ty'⟩ := raw.cellAt ka tw
  obtain ⟨z,zw,_⟩ := hw.1.1
  obtain ⟨o,ow,zo⟩ := hw.1.2 _ zw
  obtain ⟨v,vw,opp⟩ := oppositeNat hw (ColumnZero k y z)
  obtain ⟨g,gg,read⟩ := constantGraph H (A := el o) (B := el w) ⟨o,fun _ => Iff.rfl⟩ (c := v) vw
  obtain ⟨m,x,mw,_,sib,_,mx,req,_⟩ := trials t z o g g tw zw ow gg gg
  have same := req.2 z v (succMem zo) ((read _ _).mpr ⟨succMem zo,rfl⟩)
  have diff : ¬ (ColumnZero k y z ↔ ColumnZero k x z) := fun eq => opp (eq.trans same).symm
  refine ⟨m,x,y,mw,?_,sib,ty',mx,z,zw,diff⟩
  intro eq
  subst m
  cases raw.cellUnique ty' mx
  exact diff Iff.rfl

theorem PreparedSide.originalSplit (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (prep : PreparedSide w a L W k i j l c p q e D₀ U Y₀) :
    ∀ m x, rel Y₀ k m x ↔ rel D₀ k m x := by
  obtain ⟨_,_,_,_,_,_,left,right'⟩ := prep.copies
  have nk : k ≠ i := by intro eq; subst i; exact noSelfMem H k (succMem ki)
  have nj : k ≠ j := by
    intro eq
    subst j
    exact noSelfMem H i ((ordMember trees.height ia).1 k (succMem ki) i (succMem ij))
  intro m x
  simp only [rel,← right'.2.1 k nj,← left.2.1 k nk]

theorem DiagramMove.bottomFixed (zk : void k) (mv : DiagramMove w a L W U D₀ Y₀)
    (mt : rel U k m t) (mx : rel D₀ k m x) : rel Y₀ k t x := by
  obtain ⟨y,ty'⟩ := mv.target.cellAt (mv.per.types mt).1 (mv.per.types mt).2.2
  rcases mv.cell mt mx ty' with ⟨_,rfl⟩|⟨j,jk,_⟩|⟨lk,_⟩
  · exact ty'
  · exact (zk j (succMem jk)).elim
  exact (lk.1 zk).elim

theorem AvoidsSlot.excludes (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (avoid : AvoidsSlot w p₄ k t x r) (ry : val p₄ r Y) (tx : rel Y k t x) : False := by
  obtain ⟨Z,y,rz,ty',n,_,ne⟩ := avoid
  cases unique pair'.graphs.1 ry rz
  cases ((chart.space _).mp (typed pair'.graphs.1 ry).2).cellUnique tx ty'
  exact ne Iff.rfl

end IU4102.Native
