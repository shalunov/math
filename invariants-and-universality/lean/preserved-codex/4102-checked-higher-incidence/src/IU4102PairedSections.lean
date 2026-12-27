import IU4102PairAxes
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



/-- Both fixed streams retain their coordinates in S. All complementary
coordinates of both components can be varied in one residual test. -/
def PairedSection (w u v S D x y : V) : Prop :=
  ∃ T, RealTests w T ∧ ∀ s b c, val u s b → val v s c → Passes w T s →
    ∃ r l m, val u r l ∧ val v r m ∧ FixedHead w x S b l ∧ FixedHead w y S c m ∧ Passes w D r

theorem StreamProduct.pairedSections (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (S : V) (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ p x y, val u p x → val v p y → Passes w A p → PairedSection w u v S D x y := by
  obtain ⟨g,mix⟩ := splicer H prod S
  obtain ⟨t,ot,axes⟩ := prod.transpose H hw
  obtain ⟨h,oh,step⟩ := prod.openCoupling H hw prod mix.openMap mix.openMap
  obtain ⟨f,of',comp⟩ := ot.after H oh
  obtain ⟨U,gu,read⟩ := doubleTests H hw tests of' of'
  obtain ⟨A,ga,section'⟩ := prod.sections H hw ad gu
  refine ⟨A,ga,?_⟩
  intro p x y px py pass
  have gp := (typed prod.fst px).1
  obtain ⟨T,gt,get⟩ := section' p gp pass
  refine ⟨T,gt,?_⟩
  intro s b c sb sc ps
  obtain ⟨q,qp,qs⟩ := prod.pair p s gp (typed prod.fst sb).1
  obtain ⟨i,ix,ib⟩ := prod.pair x b (typed prod.fst px).2 (typed prod.fst sb).2
  obtain ⟨j,jy,jc⟩ := prod.pair y c (typed prod.snd py).2 (typed prod.snd sc).2
  obtain ⟨d,di,dj⟩ := prod.pair i j (typed prod.fst ix).1 (typed prod.fst jy).1
  have qd := (axes q d).mpr ⟨p,s,i,j,x,y,b,c,qp,qs,di,dj,px,py,sb,sc,ix,ib,jy,jc⟩
  obtain ⟨l,il⟩ := total mix.openMap.fn (typed prod.fst ix).1
  obtain ⟨m,jm⟩ := total mix.openMap.fn (typed prod.fst jy).1
  obtain ⟨r,rl,rm⟩ := prod.pair l m (typed mix.openMap.fn il).2 (typed mix.openMap.fn jm).2
  have qr := (comp q r).mpr ⟨d,qd,step d i j l m r di dj il jm rl rm⟩
  exact ⟨r,l,m,rl,rm,(mix.atPair ix ib).mp il,(mix.atPair jy jc).mp jm,
    (read q r r qr qr ((get q s qp qs).mp ps)).1⟩

theorem StreamProduct.sectionsWithTests (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (S : V) (tests : RealTests w D)
    (left : RealTests w U₀) (right' : RealTests w U₁) (joint : RealTests w U₂) :
    ∃ p x y, val u p x ∧ val v p y ∧ Passes w U₀ x ∧ Passes w U₁ y ∧ Passes w U₂ p ∧
      PairedSection w u v S D x y := by
  obtain ⟨A,ga,get⟩ := prod.pairedSections H hw ad S tests
  obtain ⟨B,gb,both'⟩ := intersectTests H hw ga joint
  obtain ⟨C,gc,sect⟩ := prod.sections H hw ad gb
  obtain ⟨P,gp,pre⟩ := intersectTests H hw gc left
  obtain ⟨x,gx,pass⟩ := passRealTests H hw ad gp
  obtain ⟨px,lx⟩ := (pre x).mp pass
  obtain ⟨T,gt,hit⟩ := sect x gx px
  obtain ⟨Q,gq,post⟩ := intersectTests H hw gt right'
  obtain ⟨y,gy,out⟩ := passRealTests H hw ad gq
  obtain ⟨py,ry⟩ := (post y).mp out
  obtain ⟨p,fx,fy⟩ := prod.pair x y gx gy
  obtain ⟨pa,pj⟩ := (both' p).mp ((hit p y fx fy).mp py)
  exact ⟨p,x,y,fx,fy,lx,ry,pj,get p x y fx fy pa⟩

end IU4102.Native
