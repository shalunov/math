import RelayStockCopies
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

noncomputable def deckRequests (V : ZFCModel.{0}) :=
  [ciOnDeck.choose,housingLaw] ++ (needsVotes V [benchStatement]).choose ++
    (needsEveryCheck V).choose ++
      (ownDense :: requestNames V ((needList V [benchStatement]).choose ++ []))

theorem beamMap (f : V.obj) (z : V.app f V.empty = V.empty)
    (π i A C₀ R Z k H : V.obj) :
    V.app f ∘ beamArgs V.empty π i A C₀ R Z k H =
      beamArgs V.empty (V.app f π) (V.app f i) (V.app f A) (V.app f C₀)
        (V.app f R) (V.app f Z) (V.app f k) (V.app f H) := by
  funext t
  let s := push V.empty (push π (push i (push A (push C₀ (push R (push Z (push k (V.env H))))))))
  change (V.app f ∘ s) t.val = _
  unfold s
  have mp (x : V.obj) (r : Nat → V.obj) :
      V.app f ∘ push x r = push (V.app f x) (V.app f ∘ r) := by
    funext i
    cases i <;> rfl
  simp only [mp,z]
  rfl

theorem InnerHull.mounted_votes [Countable V.obj] (h : InnerHull V forms X S U f)
    (m : ∀ θ ∈ deckRequests V, θ ∈ forms)
    (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q) (j : V.mem J V.omegaTwo)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (w : Fixtures V P L k Z) (e : V.mem J S) (b : V.mem N.carrier S)
    (r : V.mem N.edges S) (p : V.mem π S) (a : V.mem Z S) (d : V.mem k S) :
    deckVotes V U (V.app f J) (V.app f N.carrier) (V.app f N.edges)
      (V.app f π) (V.app f Z) (V.app f k) := by
  have head : ∀ θ ∈ [ciOnDeck.choose,housingLaw], θ ∈ forms :=
    fun _ u => m _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ u)))
  constructor
  · have v := (h.sat (r₀ := V.env V.omega) (head housingLaw (by simp))
      (fun _ => h.c.hull.nat)).mpr (housing_true V _)
    change Sat V U (V.env (V.app f V.omega)) housingLaw at v
    rwa [h.c.omega] at v
  intro i' j' A' C' L' H' i₀ j₀ x₀ y₀ l₀ h₀
  obtain ⟨i,i₁,rfl⟩ := h.c.maps.2 _ i₀
  obtain ⟨a',j₁,rfl⟩ := h.c.maps.2 _ j₀
  obtain ⟨A,x₁,rfl⟩ := h.c.maps.2 _ x₀
  obtain ⟨C',y₁,rfl⟩ := h.c.maps.2 _ y₀
  obtain ⟨R,l₁,rfl⟩ := h.c.maps.2 _ l₀
  obtain ⟨H,h₁,rfl⟩ := h.c.maps.2 _ h₀
  intro v
  obtain ⟨O,M,c₁,c₂,t⟩ := originalVote sys c j N w
    ((h.at_deck (head _ List.mem_cons_self) e b r i₁ j₁ x₁ y₁ l₁ h₁).mp v) π
  subst A R
  have chk := (needsEveryCheck V).choose_spec S (fun _ i =>
    h.honest _ (m _ (List.mem_append_left _ (List.mem_append_right _ i))))
  have votes := (needsVotes V [benchStatement]).choose_spec S (fun _ i =>
    h.honest _ (m _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ i)))))
    h.c.hull.nat
  have g := h.restrict (l := ownDense :: requestNames V
    ((needList V [benchStatement]).choose ++ [])) (fun _ i => m _ (List.mem_append_right _ i))
  have u := g.evaluations (M := M) votes chk x₁ l₁
    (beamInside (h.c.hull.digits _ V.laws.infinity.1.1) p i₁ x₁ y₁ r a d h₁) t
  rw [beamMap f (h.c.digit V.laws.infinity.1.1)] at u
  exact u

end IU13B2.Dyadic.InternalTree.Loom
