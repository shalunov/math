import IU4102DisplacedColumns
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


theorem OpenParam.after (H : ZF V) (op : OpenParam w g) (op' : OpenParam w h) :
    ∃ f, OpenParam w f ∧ ∀ x z, val f x z ↔ ∃ y, val g x y ∧ val h y z := by
  obtain ⟨f,gf,read⟩ := chain H op.fn op'.fn
  refine ⟨f,⟨gf,?_,?_⟩,read⟩
  · intro x z k xz kw
    obtain ⟨y,xy,yz⟩ := (read x z).mp xz
    obtain ⟨l,lw,ok⟩ := op'.continuous y z k yz kw
    obtain ⟨d,dw,step⟩ := op.continuous x y l xy lw
    refine ⟨d,dw,?_⟩
    intro r t rt eq
    obtain ⟨s,rs,st⟩ := (read r t).mp rt
    exact ok s t st (step r s rs eq)
  intro x z k xz kw
  obtain ⟨y,xy,yz⟩ := (read x z).mp xz
  obtain ⟨l,lw,step⟩ := op.openMap x y k xy kw
  obtain ⟨d,dw,ok⟩ := op'.openMap y z l yz lw
  refine ⟨d,dw,?_⟩
  intro t gt eq
  obtain ⟨s,st,ys⟩ := ok t gt eq
  obtain ⟨r,rs,xr⟩ := step s (typed op'.fn st).1 ys
  exact ⟨r,(read r t).mpr ⟨s,rs,st⟩,xr⟩

theorem CodeMotion.diagram (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (trees : AddressTrees w a L W) (per : TreeAction w a L W U) (chart : PhysicalChart w a I z o N X p)
    (mv : CodeMotion w I z o N L W U x y) (xd : val p x D) (yt : val p y T) :
    DiagramMove w a L W U D T := by
  have rd := (chart.space D).mp (typed chart.fn xd).2
  have rt := (chart.space T).mp (typed chart.fn yt).2
  obtain ⟨D',rd',read⟩ := per.diagram H trees rd
  obtain ⟨j,_,zj⟩ := trees.nats.1.1
  have move : DiagramMove w a L W U D D' := ⟨per,rd,rd',(read D').mpr rfl⟩
  have eq := mv.completed (k := j) H num bank per trees chart (typed chart.fn xd).1 xd yt
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) move rt (fun i ij => (zj i ij).elim)
  exact eq ▸ move

def LinkedInputs (w a L W U p g h : V) : Prop :=
  ∀ r x y D T, val g r x → val h r y → val p x D → val p y T → DiagramMove w a L W U D T

theorem Displaced.windows (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (trees : AddressTrees w a L W) (per : TreeAction w a L W U) (chart : PhysicalChart w a I z o N X p)
    (far : Displaced w I z o N k U) (gx : maps x w w) (gy : maps y w w) (kw : k ∈ w) :
    ∃ g h, OpenParam w g ∧ OpenParam w h ∧ InsideWord g x k ∧ InsideWord h y k ∧
      LinkedInputs w a L W U p g h := by
  have hw := trees.nats
  obtain ⟨f,lift'⟩ := liftGraph H num bank per trees
  have op := lift'.isOpen H num bank per trees
  obtain ⟨U',inv,rev⟩ := per.inverse H
  obtain ⟨s,gs,es⟩ := codeMotion H num bank inv trees gy
  have sy := ((es s).mpr rfl).reverse H num bank inv trees per (fun i l m => (rev i m l).symm) gy
  obtain ⟨a₀,ga,ea⟩ := fixedHead H gx k gs
  have joint := (ea a₀).mpr rfl
  obtain ⟨b,ab⟩ := total op.fn ga
  have test (r : V) := far.stable (r := r) H num bank trees per gs ga sy ((lift'.read a₀ b).mp ab).2
    (fun _ bad v => (joint.tail bad v).symm)
  obtain ⟨d,dw,ctrl⟩ := op.continuous a₀ b k ab kw
  obtain ⟨l,lw,kl,dl⟩ := jointLength H hw kw dw
  obtain ⟨g,og,inside,_⟩ := wordCylinder H hw ga lw
  obtain ⟨h₀,oh₀,post⟩ := og.after H op
  obtain ⟨j,oj,hit,read⟩ := wordCylinder H hw gy kw
  obtain ⟨h,oh,last⟩ := oh₀.after H oj
  refine ⟨g,h,og,oh,fun r u ru => joint.head.trans ((inside r u ru).cut kl),?_,?_⟩
  · intro r v rv
    obtain ⟨t,_,tv⟩ := (last r v).mp rv
    exact hit t v tv
  intro r u v D T ru rv ud vt
  obtain ⟨t,rt,tv⟩ := (last r v).mp rv
  obtain ⟨u',ru',ut⟩ := (post r t).mp rt
  have eu := unique og.fn ru' ru
  subst u'
  obtain ⟨D',td⟩ := total chart.fn (typed op.fn ut).2
  have bt := ctrl u t ut ((inside r u ru).cut dl)
  have join := ((read t v).mp tv).2
  have eq : D' = T := by
    apply chart.same H hw num bank td vt
    intro n _
    by_cases nk : n ∈ k
    · intro i m s pos
      have eq' (d' : V) : val t n d' ↔ val v n d' :=
        (bt n d' nk).symm.trans ((test n nk ⟨i,m,s,pos⟩ d').symm.trans (join.head n d' nk))
      exact digitProfileOfVal eq' i m s pos
    exact digitProfileOfVal (fun d' => (join.tail nk d').symm)
  exact eq ▸ ((lift'.read u t).mp ut).2.diagram H num bank trees per chart ud td

end IU4102.Native
