import IU4102UnrestrictedOuters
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



/-- Residual images under an internal open surjection of streams.
No choice of points or sections is made in the model. -/
theorem OpenParam.imageTests (H : ZF V) (hw : omega w) (ad : AD w)
    (op : OpenParam w p) (cover : onto p (RealStream w)) (tests : RealTests w D) :
    ∃ T, RealTests w T ∧ ∀ y, maps y w w → Passes w T y → ∃ x, val p x y ∧ Passes w D x := by
  obtain ⟨R',hr⟩ := graphSpace H w w
  obtain ⟨Z',hz⟩ := sep H R' (fun y => ¬ ∃ x, val p x y ∧ Passes w D x)
    (.imp (ex (both (valF 2 0 1) (internalPassesF 3 4 0))) .bot)
    (push p (push w (fun _ => D))) (by intro; simp only [sat,Not,exS,andS,valS,internalPassesS,push])
  rcases windowOrResidual H hw ad Z' with ⟨r,d,gr,dw,U,gu,no⟩|⟨U,gu,miss⟩
  · obtain ⟨x,xr⟩ := cover r gr
    obtain ⟨l,lw,ctrl⟩ := op.continuous x r d xr dw
    obtain ⟨B,gb,read⟩ := doubleTests H hw gu op op
    obtain ⟨A,ga,get⟩ := intersectTests H hw tests gb
    obtain ⟨s,gs,eq,ps⟩ := passInWord H hw ad ga (typed op.fn xr).1 lw
    obtain ⟨t,st⟩ := total op.fn gs
    obtain ⟨ds,bs⟩ := (get s).mp ps
    have bad := no t (typed op.fn st).2 (ctrl s t st eq) (read s t t st st bs).1
    exact (((hz t).mp bad).2 ⟨s,st,ds⟩).elim
  exact ⟨U,gu,fun y gy py => Classical.byContradiction fun bad =>
    miss y gy py ((hz y).mpr ⟨(hr y).mpr gy,bad⟩)⟩

/-- A single residual lift works for all subsequent choices of the
background away from the split. -/
theorem residualWire (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ad : AD w) (gh : maps h w w) (ih : inj h)
    (k : V) (tests : RealTests w U) :
    ∃ T, RealTests w T ∧ ∀ x, maps x w w → Passes w T x →
      ∃ b, maps b w w ∧ Passes w U b ∧ AlignedDigits w I z o N k h x b := by
  obtain ⟨f,g,r,col⟩ := threeInjections H hw ad
  obtain ⟨q,gq,iq,wire⟩ := wireSlots H hw num bank gh ih col k
  obtain ⟨u,ou,read⟩ := coordinateProjection H hw gq iq
  obtain ⟨v,ov,read'⟩ := coordinateProjection H hw col.first col.i₀
  obtain ⟨A,ga,get⟩ := doubleTests H hw tests ov ov
  have cov : onto u (RealStream w) := by
    intro x gx
    obtain ⟨s,_,sx⟩ := coordinateOnto H gq iq read gx
    exact ⟨s,sx⟩
  obtain ⟨T,gt,lift'⟩ := ou.imageTests H hw ad cov ga
  refine ⟨T,gt,?_⟩
  intro x gx px
  obtain ⟨s,sx,ps⟩ := lift' x gx px
  obtain ⟨b,sb⟩ := total ov.fn (typed ou.fn sx).1
  refine ⟨b,(typed ov.fn sb).2,(get s b b sb sb ps).1,?_⟩
  intro i j key d
  have jw : j ∈ w := by
    obtain ⟨_,_,_,_,_,k'⟩ := key
    exact k'.1
  obtain ⟨l,jl⟩ := total col.first jw
  exact (((read s x).mp sx).2.2 i l (wire i j l key jl) d).trans
    (((read' s b).mp sb).2.2 j l jl d).symm

end IU4102.Native
