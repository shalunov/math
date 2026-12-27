import IU4102MatchSelected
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
set_option maxHeartbeats 1600000 in
theorem allHeightPhysicalCharts (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O t p S J z' o e N' h u v D,
      ladder w a L ∧ tower w a L C E Q ∧
      FixedDiagram w a L C E Q W P A G K M X B F' R Y q O ∧
      Presentation w X O R a Q S p ∧ PrefixGeometry Q a S ∧ Attained Q S a ∧
      graph t (el X) (cls (el X) (meet R a)) ∧
      (∀ x Z, val t x Z → rawClass X R a x Z) ∧
      PairNumbering w J z' o ∧ ColumnBank w a J z' o e N' ∧
      PhysicalChart w a J z' o N' X h ∧ StreamProduct w u v ∧ RealTests w D ∧
      (∀ x, maps x w w → (Passes w D x ↔ FreeColumns w J z' o x)) ∧
      (∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∃ Z U T j, ChartTable w X θ F₀ t Z U T ∧
          ObserverPassages w a L W X O R B E J z' o N' θ F₀ t T D h u v j ∧
          ObserverDisagreement w a L W X O R B E J z' o N' θ F₀ t T D h u v j ∧
          ObserverChartTests w a L W X O R B E J z' o N' θ F₀ t T D h u v j) ∧
      (PairRecoding w a X O R B E ↔ Simultaneous w X O R a) ∧
      (Simultaneous w X O R a →
        (∀ θ T N', ord θ → legal Q a θ T N' → ∃ j m, CutPullback Q a S θ N' j m) ∧
        (∃ L', ladder w a L') ∧
        ∀ L', ladder w a L' → (∃ C' E' Q', tower w a L' C' E' Q') ∧
          ∀ C' E' Q', tower w a L' C' E' Q' →
            ∀ θ T U, ord θ → rules T θ → sub U θ → bounds Q' a θ T U) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z,_,_,_,_,_,_,t,_,p,S,J,z',o,D,e,N',h,u,v,
    lad,tw,_,zz,tr,data,_,_,_,_,_,_,present,geometry,attained,gt,read,_,_,num,tests,free,
    bank,chart,prod,get,iff',receiver⟩ := allHeightWindows H hw ad ha pa cnt
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  refine ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,t,p,S,J,z',o,e,N',h,u,v,D,lad,tw,data,
    present,geometry,attained,gt,read,num,bank,chart,prod,tests,free,?_,iff',receiver⟩
  intro θ F₀ ht ls
  obtain ⟨Z,U,T,j,tab,_,dis,_,_,obs⟩ := get θ F₀ ht ls
  exact ⟨Z,U,T,j,tab,obs,dis,
    obs.selected H trees zz tr num bank chart data lad tw ad gt read ls⟩

end IU4102.Native
