import IU4102MovingBanks
import IU4102CrossHit
import IU4102NegativeVector
import IU4102ResidualVector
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

theorem OpenTypedChart.indexWindows (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₁ local₁)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) :
    IndexWindows w a L W V₀ V₁ :=
  full.indexWindowsOfDisplacement H trees num bank chart prod ka ki ij wing mid
    (fun _ _ dw bw => movingBanks H trees ad zz tr num bank ka ki ij wing mid wing mid dw bw)

set_option maxHeartbeats 1800000 in
/-- Any original typed chart with the indicated private side admits
one negative test simultaneously for the entire ordinal family. -/
theorem OpenTypedChart.allNegative (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ad : AD w)
    (oθ : ord θ) (ls : MapList X R a θ F₀)
    (gt : graph t (el X) (cls (el X) (meet R a))) (rt : ∀ x D, val t x D → rawClass X R a x D)
    (base : ResidualVector w F₀ t J k p₄ p₅)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) :
    ResidualNegative w F₀ t J k V₀ V₁ := by
  have hw := trees.nats
  have ha := trees.height
  have lad := trees.ladders
  have prod := pair'.splice.product
  have win := full.indexWindows H trees ad zz tr num bank chart prod ka ki ij wing mid
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pat⟩ :=
    trees.dualPattern H ad k i j priv₀ priv₀ local₀ local₀ local₂ local₂
  obtain ⟨_,seed⟩ := data.initialTriple H hw ha lad tw ka ki ij pat
  obtain ⟨_,_,left⟩ := pair'.fullTyped H hw ha num bank chart mask ka ki ij
    pat.out₀ pat.mid₀ seed.in₀ seed.in₂ seed.left
  obtain ⟨_,_,right⟩ := pair'.fullTyped H hw ha num bank chart mask ka ki ij
    pat.out₁ pat.mid₁ seed.in₁ seed.in₂ seed.right
  obtain ⟨d,dw,_⟩ := hw.1.1
  obtain ⟨_,_,cross₀,_⟩ := movingBanks H trees ad zz tr num bank ka ki ij pat.out₀ pat.mid₀ wing mid dw dw
  obtain ⟨_,_,cross₁,_⟩ := movingBanks H trees ad zz tr num bank ka ki ij pat.out₁ pat.mid₁ wing mid dw dw
  apply win.residualNegative H hw ad ha data lad tw oθ ls gt rt full.graphs
  intro h f b hf hb kb
  refine (data.observerDichotomy H hw ha lad tw ad gt rt full.graphs win f).resolve_left ?_
  intro hit
  obtain ⟨D,td,good⟩ := base
  have miss : ResidualMiss w t f p₄ p₅ := by
    refine ⟨D,td,?_⟩
    rintro r _ ok ⟨x,y,rx,ry,obs⟩
    rcases (good _ _ _ _ _ _ ok hf hb rx ry).mp obs with bk|eq
    · exact asymm H kb bk
    subst b
    exact noSelfMem H _ kb
  exact pat.agreementObstruction H trees zz tr data lad tw ki ij ka num bank chart mask pair'
    ad left right gt rt (ls.2 h f hf) miss
    (cross₀.pullHit H trees num bank chart prod ka ki ij pat.out₀ pat.mid₀ wing mid
      left full data tw ad gt rt hit)
    (cross₁.pullHit H trees num bank chart prod ka ki ij pat.out₁ pat.mid₁ wing mid
      right full data tw ad gt rt hit)

#print axioms OpenTypedChart.indexWindows
#print axioms OpenTypedChart.allNegative
end IU4102.Native
