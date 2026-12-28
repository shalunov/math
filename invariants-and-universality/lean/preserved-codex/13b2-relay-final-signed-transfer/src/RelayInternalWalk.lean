import RelayInternalStep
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

theorem make_walk (d : findsDense V A) (o : OrderOn V P L) (m : V.mem L A)
    (r : V.Map w V.omega A) (s : ∀ x, V.mem x S ↔ V.mem x A ∧ V.mem x P) (b : V.mem p S) :
    ∃ g, V.Map g V.omega S ∧ V.app g V.empty = p ∧ ∀ i, V.mem i V.omega →
      V.atPair L (V.app g (V.succ i)) (V.app g i) ∧
        (DenseOn V P L (V.app w i) → V.mem (V.app g (V.succ i)) (V.app w i)) := by
  obtain ⟨K,k⟩ := V.cartesian V.omega S
  obtain ⟨u,a,h⟩ := to_dense_rows d o m r s k
  have z := V.laws.infinity.1.1
  obtain ⟨v,t,c⟩ := V.iterate a ((product_entry k _ _).mpr ⟨z,b⟩)
  have first := map_at t c.1
  have step (i) (j : V.mem i V.omega) (x) (e : V.app v i = V.ordered i x) :
      ∃ y, V.app v (V.succ i) = V.ordered (V.succ i) y ∧ V.atPair L y x ∧
        (DenseOn V P L (V.app w i) → V.mem y (V.app w i)) := by
    obtain ⟨_,_,_,q,_,u₀,j₀,rfl,k₀,d₀,s₀⟩ := h _ (t.2 _ j).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (u₀.symm.trans e)
    rw [map_at r j₀]
    exact ⟨q,(V.run_eval a t c _ j).trans k₀,d₀,s₀⟩
  have it : ∀ i, V.mem i V.omega → ∃ x y, V.atPair v i y ∧ y = V.ordered i x := by
    refine V.induct (V.env v)
      (fun s => ∃ x y, V.atPair (s 1) (s 0) y ∧ y = V.ordered (s 0) x)
      (by int16410) ⟨p,_,c.1,rfl⟩ ?_
    rintro i j ⟨x,y,u₀,e⟩
    obtain ⟨q,l,_⟩ := step i j x ((map_at t u₀).trans e)
    exact ⟨q,_,(t.2 _ (V.laws.infinity.1.2 _ j)).2,l⟩
  obtain ⟨_,f₁⟩ := V.relate V.omega S (V.env v)
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ y = V.ordered (s 0) (s 1)) (by int16410)
  obtain ⟨g,u₁,e⟩ := select f₁ (by
    intro i j
    obtain ⟨x,y,v₁,rfl⟩ := it i j
    have l := (t.2 _ j).1
    rw [map_at t v₁] at l
    exact ⟨x,((product_entry k _ _).mp l).2,_,v₁,rfl⟩)
  have pair (i) (j : V.mem i V.omega) : V.app v i = V.ordered i (V.app g i) := by
    obtain ⟨_,r₁,d₁⟩ := e _ j
    exact (map_at t r₁).trans d₁
  refine ⟨g,u₁,(ordered_inj (M := V) ((pair _ z).symm.trans first)).2,?_⟩
  intro i j
  obtain ⟨_,q,n,l⟩ := step i j _ (pair _ j)
  rw [(ordered_inj (M := V) ((pair _ (V.laws.infinity.1.2 _ j)).symm.trans q)).2]
  exact ⟨n,l⟩

end IU13B2.Dyadic.InternalTree.Loom
