import RiseTwin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

theorem interlock (it : Iteration V P L T D₀) (β₀ : V.mem β V.omegaTwo)
    (δ₀ : V.mem δ V.omegaTwo) (βδ : V.sub β δ) (h : FixedThrough V P L D₀ f g r β)
    (w : Doubles V f g p q) (p₀ : V.mem p P) (q₀ : V.mem q P) (r₀ : V.mem r P)
    (rp : V.atPair L r p) (eq : early V q δ)
    (gap : ∀ x, support V p x → V.mem x δ → V.mem x β) :
    Bank13B2.common V P L p q := by
  obtain ⟨u,pr⟩ := prefix_exists V r β
  obtain ⟨v,pq⟩ := prefix_exists V q β
  obtain ⟨z,pp⟩ := prefix_exists V p δ
  have o := ord_mem V.laws.omegaTwo_spec.1.1 β₀
  have t := ord_mem V.laws.omegaTwo_spec.1.1 δ₀
  have i := prefix_condition it r₀ o pr
  have j := prefix_condition it q₀ o pq
  have k := prefix_condition it p₀ t pp
  have l : V.atPair L u v := by
    apply compress it β₀ r₀ pr j (prefix_early pq)
    apply (it.order _ _ r₀ j).mpr
    intro a x b
    obtain ⟨y,d⟩ := (restrict_pair pq _ _).mp b
    exact h _ _ _ w p₀ q₀ r₀ (it.orderOn.refl _ r₀) rp _ _ d y
  have uz : V.atPair L u z := by
    apply compress it β₀ r₀ pr k
    · rintro a ⟨x,m⟩
      obtain ⟨y,d⟩ := (restrict_pair pp _ _).mp m
      exact gap _ ⟨_,y⟩ d
    exact it.transitive _ _ _ r₀ p₀ k rp (it.projections.restrict _ δ₀ _ _ p₀ pp).2.1
  obtain ⟨R,c⟩ := cut_exists V P δ
  have ui := (c _).mpr ⟨i,fun _ a => βδ _ (prefix_early pr _ a)⟩
  obtain ⟨y,y₀,yq,yu⟩ := restrict_common it t c ((c _).mpr ⟨q₀,eq⟩) ui
    ((it.projections.restrict _ β₀ _ _ q₀ pq).2.2.2 _ i (prefix_early pr) l)
  have b := ((c _).mp y₀).1
  obtain ⟨a,s,l',m⟩ := past it p₀ δ₀ c pp y₀ (it.transitive _ _ _ b i k yu uz)
  exact ⟨_,s,l',it.transitive _ _ _ s b q₀ m yq⟩

end IU13B2.Dyadic.InternalTree.Rise
