import RelayUniformFound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

theorem Diagram.table_drop (b : Diagram V π Y d r) (t : V.isTrans U)
    (k : inColumn V d Y U D) (m : V.mem B V.omega) : tableDrop V π r D B := by
  intro i j a c w
  obtain ⟨u,l⟩ := (k.2 _).mp a
  have v := ((k.2 _).mp c).1
  obtain ⟨p,_,y⟩ := (b.live m u v).mp w
  let x := V.app d j
  let z := V.ordered x p
  have n : V.mem z U := t _ l _ y
  have h : V.mem (V.pair x p) z := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
  have f := t _ n _ h
  obtain ⟨g,q,e⟩ := b.onto _ (k.1 _ f)
  obtain ⟨o,s,i'⟩ := b.onto _ (k.1 _ n)
  refine ⟨g,o,(k.2 _).mpr ⟨q,e.symm ▸ f⟩,(k.2 _).mpr ⟨s,i'.symm ▸ n⟩,
    (b.bit _ _ v q).mpr ?_,(b.bit _ _ q s).mpr ?_,(b.bit _ _ s u).mpr ?_⟩
  · rw [e]
    exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  · rw [e,i']
    exact h
  rw [i']
  exact y

end IU13B2.Dyadic.InternalTree.Loom
