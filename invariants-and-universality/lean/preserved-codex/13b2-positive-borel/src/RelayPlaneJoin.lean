import RelayPlaneSigma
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

theorem address_bound (d : Grid V π) :
    ∀ k, V.mem k V.omega → ∃ b, V.mem b V.omega ∧
      ∀ i j n, V.mem n k → Address V π i j n → V.mem j b := by
  refine V.induct (push V.omega (V.env π)) (fun s => ∃ b, V.mem b (s 1) ∧
    ∀ i j n, V.mem n (s 0) → Address V (s 2) i j n → V.mem j b)
    (by unfold Address; int16410) ?_ ?_
  · exact ⟨_,V.laws.infinity.1.1,fun _ _ _ v => (V.laws.empty_spec _ v).elim⟩
  rintro k _ ⟨b,m,p⟩
  change V.mem b V.omega at m
  change ∀ i j n, V.mem n k → Address V π i j n → V.mem j b at p
  by_cases h : ∃ i j, Address V π i j k
  · obtain ⟨i,j,w⟩ := h
    obtain ⟨a,l,u,v⟩ := InternalTree.larger m (V.laws.infinity.1.2 _ (address_fields d w).2.1)
    refine ⟨a,l,?_⟩
    intro x y n t z
    change Address V π x y n at z
    rcases (V.mem_succ k n).mp t with r|rfl
    · exact u _ (p _ _ _ r z)
    exact v _ ((d.unique w z).2 ▸ end_mem _ _)
  refine ⟨b,m,?_⟩
  intro x y n t z
  rcases (V.mem_succ k n).mp t with r|rfl
  · exact p _ _ _ r z
  exact (h ⟨x,y,z⟩).elim

theorem join_prefix {x' y' t' : V.obj} (h : JoinBits V π x y t) (w : JoinBits V π x' y' t')
    (p : ∀ i j n, V.mem n k → Address V π i j n → V.mem j b)
    (u : MatchesWord V x x' b) (v : MatchesWord V y y' b) : MatchesWord V t t' k := by
  intro n m
  rw [h,w]
  constructor
  · rintro (⟨j,a,z⟩ | ⟨j,a,z⟩)
    · exact .inl ⟨j,(u _ (p _ _ _ m z)).mp a,z⟩
    exact .inr ⟨j,(v _ (p _ _ _ m z)).mp a,z⟩
  rintro (⟨j,a,z⟩ | ⟨j,a,z⟩)
  · exact .inl ⟨j,(u _ (p _ _ _ m z)).mpr a,z⟩
  exact .inr ⟨j,(v _ (p _ _ _ m z)).mpr a,z⟩

def joined (V : ZFCModel.{0}) (π X f : V.obj) :=
  V.Map f X (C V) ∧ ∀ x y, V.mem x (C V) → V.mem y (C V) →
    JoinBits V π x y (V.app f (V.ordered x y))

theorem joined.exists (d : Grid V π) (p : V.Product (C V) (C V) X) : ∃ f, joined V π X f := by
  obtain ⟨_,r⟩ := V.relate X (C V) (push π (push V.empty (V.env V.one)))
    (fun s => ∃ x y, s 0 = V.ordered x y ∧ ∀ n, V.mem n (s 1) ↔
      (∃ i, V.mem i x ∧ Address V (s 2) (s 3) i n) ∨ ∃ i, V.mem i y ∧ Address V (s 2) (s 4) i n)
    (by unfold Address; int16410)
  change V.Rel X (C V) _ (fun z t => ∃ x y, z = V.ordered x y ∧ JoinBits V π x y t) at r
  obtain ⟨f,m,w⟩ := select r (by
    intro z a
    obtain ⟨x,y,_,_,rfl⟩ := (p _).mp a
    obtain ⟨_,v,h⟩ := join_bits d x y
    exact ⟨_,v,x,y,rfl,h⟩)
  refine ⟨_,m,?_⟩
  intro x y u v
  obtain ⟨_,_,k,q⟩ := w _ ((product_entry p _ _).mpr ⟨u,v⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
  exact q

end IU13B2.Dyadic.InternalTree.Loom
