import IU4102GoodCompletions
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


theorem observedChain (gt : graph t (el X) (cls (el X) (meet R a)))
    (gf : fam f (cls (el X) (meet R a))) (one : Observed t f x y) (two' : Observed t f y z) :
    Observed t f x z := observedJoin gt gf one (observedFlip two')

theorem observedTop (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D) (gf : fam f (cls (el X) (meet R a))) (dx : x ∈ X) (dy : y ∈ X) (same : meet R a x y) :
    Observed t f x y := by
  obtain ⟨A,xa⟩ := total gt dx
  obtain ⟨B,yb⟩ := total gt dy
  have eq := data.equivalence (u := a) (D := X) (fun _ v' => v') (fun _ v' => v')
  have ab : A = B := by
    apply ext H
    intro v
    exact (rt x A xa v).trans ((and_congr_right fun dv =>
      ⟨fun xv => eq.2.2 y x v dy dx dv (eq.2.1 x y dx dy same) xv,
       fun yv => eq.2.2 x y v dx dy dv same yv⟩).trans (rt y B yb v).symm)
  subst B
  obtain ⟨v,av⟩ := total gf (typed gt xa).2
  exact ⟨A,A,v,xa,yb,av,av⟩

theorem ReferenceTail.agreement (H : ZF V) (chart : PhysicalChart w a I z o N X p)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (gf : fam f (cls (el X) (meet R a)))
    (ref' : ReferenceTail w S p t f s D)
    (left : Passes w D x) (right : Passes w D y)
    (xd : val p x D₀) (yt : val p y D₁) (join : FixedHead w x S u y) :
    Observed t f D₀ D₁ := by
  obtain ⟨r,gr,er⟩ := fixedHead H (typed chart.fn xd).1 S ref'.stream
  obtain ⟨l,_,el'⟩ := fixedHead H (typed chart.fn yt).1 S ref'.stream
  have head₀ := (er r).mpr rfl
  have head₁ := (el' l).mpr rfl
  have eq := sameSplice H join head₁ head₀
  subst l
  obtain ⟨T,rT⟩ := total chart.fn gr
  exact observedJoin gt gf (ref'.reads x r D₀ T left head₀ xd rT)
    (ref'.reads y r D₁ T right head₁ yt rT)

def OnPassingDiagrams (w p R k t f T : V) : Prop :=
  ∀ x y D₀ D₁, val p x D₀ → val p y D₁ → Passes w T x → Passes w T y →
    meet R k D₀ D₁ → Observed t f D₀ D₁

theorem FixedDiagram.agreementOnPrefixes (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (obs : RawObservations w a X O Z N₀ z₀ i₁ i₂ i₃)
    (zz : void z₁) (tr : ∀ l n r, rel L l n r → TripleRank w a z₁ r)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (ka : k ∈ a)
    (gt : graph t (el X) (cls (el X) (meet R a)))
    (rt : ∀ x D, val t x D → rawClass X R a x D) (gf : fam f (cls (el X) (meet R a)))
    (ref' : ReferenceTail w S p t f s D) (good : ResidualPrefixes w S I z o D T) :
    OnPassingDiagrams w p R k t f T := by
  intro x y D₀ D₁ xd yt px py same
  obtain ⟨dx,fx,sec₀⟩ := good.point x (typed chart.fn xd).1 px
  obtain ⟨dy,fy,sec₁⟩ := good.point y (typed chart.fn yt).1 py
  obtain ⟨l,r,b,d,T₀,T₁,head₀,head₁,pb,pd,v₀,v₁,_,top⟩ :=
    data.goodCompletions H hw ha lad tw ad obs zz tr num bank chart mask ka xd yt fx fy sec₀ sec₁ same
  have left := ref'.agreement H chart gt gf dx pb xd v₀ head₀
  have right := ref'.agreement H chart gt gf dy pd yt v₁ head₁
  have bridge := observedTop H data gt rt gf (typed chart.fn v₀).2 (typed chart.fn v₁).2 top
  exact observedJoin gt gf (observedChain gt gf left bridge) right


end IU4102.Native
