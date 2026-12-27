import IU4102AllHeightDisagreement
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



/-- The two ways to code a square of physical streams. -/
structure PairAxes (u v r s : V) : Prop where
  rows : ∃ x y b c i j m n, val u r x ∧ val v r y ∧ val u s b ∧ val v s c ∧
    val u x i ∧ val v x j ∧ val u y m ∧ val v y n ∧
    val u b i ∧ val v b m ∧ val u c j ∧ val v c n

theorem PairAxes.reverse (axes : PairAxes u v r s) : PairAxes u v s r := by
  obtain ⟨⟨x,y,b,c,i,j,m,n,rx,ry,sb,sc,xi,xj,ym,yn,bi,bm,cj,cn⟩⟩ := axes
  exact ⟨b,c,x,y,i,m,j,n,sb,sc,rx,ry,bi,bm,cj,cn,xi,xj,ym,yn⟩

theorem PairAxes.word (prod : StreamProduct w u v) (axes : PairAxes u v r s)
    (axes' : PairAxes u v r₀ s₀) (kw : k ∈ w) (eq : SameWord r r₀ k) : SameWord s s₀ k := by
  obtain ⟨⟨x,y,b,c,i,j,m,n,rx,ry,sb,sc,xi,xj,ym,yn,bi,bm,cj,cn⟩⟩ := axes
  obtain ⟨⟨_,_,_,_,_,_,_,_,rx',ry',sb',sc',xi',xj',ym',yn',bi',bm',cj',cn'⟩⟩ := axes'
  have pr := prod.prefixEq
  obtain ⟨ex,ey⟩ := (pr _ _ _ _ _ _ _ rx ry rx' ry' kw).mp eq
  obtain ⟨ei,ej⟩ := (pr _ _ _ _ _ _ _ xi xj xi' xj' kw).mp ex
  obtain ⟨em,en⟩ := (pr _ _ _ _ _ _ _ ym yn ym' yn' kw).mp ey
  exact (pr _ _ _ _ _ _ _ sb sc sb' sc' kw).mpr
    ⟨(pr _ _ _ _ _ _ _ bi bm bi' bm' kw).mpr ⟨ei,em⟩,(pr _ _ _ _ _ _ _ cj cn cj' cn' kw).mpr ⟨ej,en⟩⟩

theorem StreamProduct.transpose (H : ZF V) (hw : omega w) (prod : StreamProduct w u v) :
    ∃ g, OpenParam w g ∧ ∀ r s, val g r s ↔ PairAxes u v r s := by
  obtain ⟨f₀,g₀,a₀⟩ := chain H prod.fst prod.fst
  obtain ⟨f₁,g₁,a₁⟩ := chain H prod.fst prod.snd
  obtain ⟨f₂,g₂,a₂⟩ := chain H prod.snd prod.fst
  obtain ⟨f₃,g₃,a₃⟩ := chain H prod.snd prod.snd
  obtain ⟨l,gl,L'⟩ := prod.combine H hw g₀ g₂
  obtain ⟨t,gt,T'⟩ := prod.combine H hw g₁ g₃
  obtain ⟨g,gg,G'⟩ := prod.combine H hw gl gt
  have read (r s : V) : val g r s ↔ PairAxes u v r s := by
    constructor
    · intro rs
      obtain ⟨_,b,c,rb,rc,sb,sc⟩ := (G' r s).mp rs
      obtain ⟨_,i,m,ri,rm,bi,bm⟩ := (L' r b).mp rb
      obtain ⟨_,j,n,rj,rn,cj,cn⟩ := (T' r c).mp rc
      obtain ⟨x,rx,xi⟩ := (a₀ r i).mp ri
      obtain ⟨y,ry,ym⟩ := (a₂ r m).mp rm
      obtain ⟨x',rx',xj⟩ := (a₁ r j).mp rj
      obtain ⟨y',ry',yn⟩ := (a₃ r n).mp rn
      cases unique prod.fst rx rx'
      cases unique prod.snd ry ry'
      exact ⟨x,y,b,c,i,j,m,n,rx,ry,sb,sc,xi,xj,ym,yn,bi,bm,cj,cn⟩
    rintro ⟨⟨x,y,b,c,i,j,m,n,rx,ry,sb,sc,xi,xj,ym,yn,bi,bm,cj,cn⟩⟩
    have gr := (typed prod.fst rx).1
    exact (G' r s).mpr ⟨gr,b,c,
      (L' r b).mpr ⟨gr,i,m,(a₀ r i).mpr ⟨x,rx,xi⟩,(a₂ r m).mpr ⟨y,ry,ym⟩,bi,bm⟩,
      (T' r c).mpr ⟨gr,j,n,(a₁ r j).mpr ⟨x,rx,xj⟩,(a₃ r n).mpr ⟨y,ry,yn⟩,cj,cn⟩,sb,sc⟩
  refine ⟨g,⟨gg,?_,?_⟩,read⟩
  · intro r s k rs kw
    exact ⟨k,kw,fun _ _ xy => ((read r s).mp rs).word prod ((read _ _).mp xy) kw⟩
  intro r s k rs kw
  refine ⟨k,kw,?_⟩
  intro y gy eq
  obtain ⟨x,yx⟩ := total gg gy
  have ax := (read y x).mp yx
  exact ⟨x,(read x y).mpr ax.reverse,((read r s).mp rs).reverse.word prod ax kw eq⟩

end IU4102.Native
