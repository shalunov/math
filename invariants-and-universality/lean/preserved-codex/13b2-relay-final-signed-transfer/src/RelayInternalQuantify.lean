import RelayInternalVote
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

theorem Elector.implies (h : Elector M A G) (s : ∀ i, V.mem (r₀ i) A)
    (a : askCut V (choosable V φ) A) (b : askCut V (choosable V ψ) A) :
    atVote M G r₀ (.imp φ ψ) ↔ (atVote M G r₀ φ → atVote M G r₀ ψ) := by
  constructor
  · rintro ⟨p,i,x⟩ ⟨q,j,y⟩
    obtain ⟨r,k,u,v⟩ := h.localF.directed _ i _ j
    apply h.below s b k
    intro z e
    have t := (M.edge _ _).mp e
    rw [Interpret] at x
    exact x _ ((M.edge _ _).mpr (t.trans ((M.edge _ _).mp u)))
      (lower_vote M (t.trans ((M.edge _ _).mp v)) y)
  intro d
  obtain ⟨p,i,x|x⟩ := h.decide s a
  · obtain ⟨q,j,u⟩ := d ⟨p,i,x⟩
    refine ⟨q,j,?_⟩
    rw [Interpret]
    intro r l _
    have t := (M.edge _ _).mp l
    exact ⟨r,(M.edge _ _).mpr (self t.1),lower_vote M t u⟩
  exact ⟨p,i,by rw [Interpret]; exact fun _ e k => (x _ e k).elim⟩

theorem Elector.quantify (h : Elector M A G) (s : ∀ i, V.mem (r₀ i) A)
    (a : askCut V (choosable V φ) A) (b : askCut V (testsAll V φ) A)
    (d : canRefute V φ A) :
    atVote M G r₀ (.all φ) ↔ ∀ x, V.mem x A → atVote M G (push x r₀) φ := by
  constructor
  · rintro ⟨p,i,z⟩ x m
    rw [Interpret] at z
    exact h.below (r₀ := push x r₀) (by rintro (_|n); exact m; exact s n) a i (z x)
  intro u
  have enough (p) (v : O.valid p) : ∃ q, Refines O q p ∧ testsAll V φ M.edges r₀ q := by
    by_cases e : Interpret V M.edges r₀ (.all φ) p
    · exact ⟨p,self v,.inl e⟩
    rw [Interpret] at e
    obtain ⟨x,n⟩ := not_forall.mp e
    obtain ⟨q,l⟩ := not_forall.mp n
    obtain ⟨w,k⟩ := Classical.not_imp.mp l
    exact ⟨_,(M.edge _ _).mp w,.inr ⟨x,fun r t j => k ⟨r,t,j⟩⟩⟩
  obtain ⟨p,i,y|y⟩ := h.hit s b enough
  · exact ⟨p,i,y⟩
  obtain ⟨x,k,n⟩ := d _ _ _ h.hasL (h.localF.inside _ i).1 s y
  obtain ⟨q,j,w⟩ := u _ k
  obtain ⟨r,_,t,l⟩ := h.localF.directed _ i _ j
  exact (n _ t (lower_vote M ((M.edge _ _).mp l) w)).elim

end IU13B2.Dyadic.InternalTree.Loom
