import IU4102LockRoster
import IU4102NativeStripOperator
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



theorem FitStrip.coupleAtAnyRank (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v)
    (left : FitStrip w a L W k b h₀) (right' : FitStrip w a L W k b h₁) :
    ∃ f, OpenParam w f ∧ ∀ r t, val f r t ↔ StripMix w I z o N k b u v h₀ h₁ r t := by
  obtain ⟨f,gf,rf⟩ := left.operatorAtAnyRank H trees.nats num bank prod
  obtain ⟨g,gg,rg⟩ := right'.operatorAtAnyRank H trees.nats num bank prod
  obtain ⟨h,gh,step⟩ := prod.openCoupling H trees.nats prod gf gg
  refine ⟨h,gh,?_⟩
  intro r t
  constructor
  · intro rt
    obtain ⟨l,rl⟩ := total prod.fst (typed gh.fn rt).1
    obtain ⟨m,rm⟩ := total prod.snd (typed gh.fn rt).1
    obtain ⟨x,lx⟩ := total gf.fn (typed prod.fst rl).2
    obtain ⟨y,my'⟩ := total gg.fn (typed prod.snd rm).2
    obtain ⟨d,dx,dy⟩ := prod.pair x y (typed gf.fn lx).2 (typed gg.fn my').2
    cases unique gh.fn rt (step r l m x y d rl rm lx my' dx dy)
    exact ⟨l,m,x,y,rl,rm,dx,dy,(rf _ _).mp lx,(rg _ _).mp my'⟩
  rintro ⟨l,m,x,y,rl,rm,tx,ty',lx,my'⟩
  exact step r l m x y t rl rm ((rf _ _).mpr lx) ((rg _ _).mpr my') tx ty'

theorem StripRow.openDenseAtAnyRank (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v) (index : inj J)
    (op : OpenParam w g) (tests : RealTests w D) (lw : l ∈ w)
    (read : StripRow w a L W I z o N J k u v g D l T) :
    (∀ x, x ∈ T → maps x w w) ∧ RealOpen w T ∧ RealDense w T := by
  refine ⟨fun x xt => ((read x).mp xt).1,?_⟩
  by_cases req : ∃ n b h₀ h₁, ReadyStrip w a L W I z o J k l n b h₀ h₁
  · obtain ⟨n,b,h₀,h₁,ready⟩ := req
    obtain ⟨f,of',draw⟩ := ready.2.2.2.1.coupleAtAnyRank H trees num bank prod ready.2.2.2.2
    obtain ⟨p,pop,after⟩ := op.after H of'
    have put {x y : V} (xy : val p x y) (hit : row D n y) : x ∈ T := by
      refine (read x).mpr ⟨(typed pop.fn xy).1,?_⟩
      intro n' b' h' g' ready'
      obtain ⟨rfl,rfl,_,rfl,rfl⟩ := ready.1.unique num index ready'.1
      obtain ⟨r,xr,ry⟩ := (after _ _).mp xy
      exact ⟨r,y,xr,(draw _ _).mp ry,hit⟩
    constructor
    · intro x xt
      obtain ⟨r,t,xr,rt,hit⟩ := ((read _).mp xt).2 _ _ _ _ ready
      obtain ⟨d,dw,ok⟩ := pop.pullOpen tests ((after _ _).mpr ⟨r,xr,(draw _ _).mpr rt⟩) hit
      refine ⟨d,dw,?_⟩
      intro y gy same
      obtain ⟨z,yz⟩ := total pop.fn gy
      exact put yz (ok _ _ yz same)
    intro x d gx dw
    obtain ⟨y,z,yz,same,hit⟩ := pop.pullDense tests ready.2.1 gx dw
    exact ⟨y,(typed pop.fn yz).1,same,put yz hit⟩
  have all' {x : V} (gx : maps x w w) : x ∈ T :=
    (read x).mpr ⟨gx,fun _ _ _ _ fit => (req ⟨_,_,_,_,fit⟩).elim⟩
  exact ⟨fun _ _ => ⟨l,lw,fun _ gy _ => all' gy⟩,
    fun x d gx _ => ⟨x,gx,.refl _ _,all' gx⟩⟩


theorem StreamProduct.stripRosterAtAnyRank (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v) (ad : AD w)
    (op : OpenParam w g) (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ q, Passes w A q →
      ∀ b h₀ h₁, b ∈ w → FitStrip w a L W k b h₀ → FitStrip w a L W k b h₁ →
      ∀ n, n ∈ w → StripPass w I z o N k u v g D b h₀ h₁ n q := by
  obtain ⟨J,gJ,ij⟩ := historyIndex H trees.nats ad
  obtain ⟨R,rs⟩ := graphSpace H w w
  obtain ⟨A,ga,read⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (StripRow w a L W I z o N J k u v g D) (stripRowF 2 3 4 5 6 7 8 9 10 11 12 13 14 15 1 0)
    (push w (push a (push L (push W (push I (push z (push o (push N (push J (push k (push u (push v (push g (fun _ => D))))))))))))))
    (by intros; simp only [stripRowS,push])
    (by
      intro l lw
      obtain ⟨T,rt⟩ := sep H R (DemandStrip w a L W I z o N J k u v g D l)
        (demandStripF 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 0)
        (push w (push a (push L (push W (push I (push z (push o (push N (push J (push k (push u (push v (push g (push D (fun _ => l)))))))))))))))
        (by intro; simp only [demandStripS,push])
      have rd : StripRow w a L W I z o N J k u v g D l T := fun x => (rt x).trans (and_congr (rs x) Iff.rfl)
      exact ⟨T,rd.openDenseAtAnyRank H trees num bank prod ij op tests lw,fun U => ⟨fun h' =>
        ext H fun x => (h' x).trans (rd x).symm,fun eq => eq.symm ▸ rd⟩⟩)
  refine ⟨A,ga,?_⟩
  intro q pq b h₀ h₁ bw fit₀ fit₁ n nw
  obtain ⟨l,lw,code⟩ := num.request gJ nw bw bw fit₀.1 fit₁.1
  obtain ⟨T,lt,qt⟩ := pq l lw
  exact ((((read _ _).mp lt).2 q).mp qt).2 _ _ _ _ ⟨code,nw,bw,fit₀,fit₁⟩

#print axioms StreamProduct.stripRosterAtAnyRank
end IU4102.Native
