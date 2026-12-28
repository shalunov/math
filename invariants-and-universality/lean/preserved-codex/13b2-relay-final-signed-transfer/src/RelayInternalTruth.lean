import RelayInternalQuantify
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

theorem Elector.truth (h : Elector M A G) (s : ∀ i, V.mem (r₀ i) A)
    {val : V.obj → E.obj} {Z' : E.obj} (k : NameSemantics M A G E val Z')
    (a : needBallots V φ A) :
    atVote M G r₀ φ ↔ Sat E Z' (val ∘ r₀) φ := by
  induction φ generalizing r₀ with
  | eq i j => exact k.same _ _ (s i) (s j)
  | mem i j =>
    refine Iff.trans ?_ (k.member _ _ (s i) (s j))
    constructor
    · rintro ⟨p,m,y⟩
      rw [Interpret] at y
      obtain ⟨b,⟨t,l,g⟩,v⟩ := y
      exact ⟨p,m,_,b,t,rfl,l,g,v⟩
    rintro ⟨p,m,_,b,t,_,l,g,v⟩
    exact ⟨p,m,by rw [Interpret]; exact ⟨b,⟨t,l,g⟩,v⟩⟩
  | bot =>
    exact ⟨fun ⟨_,_,j⟩ => by rw [Interpret] at j; exact j,fun b => False.elim b⟩
  | imp p q i j =>
    rw [needBallots] at a
    exact (h.implies s a.1.1 a.1.2).trans (imp_congr (i s a.2.1) (j s a.2.2))
  | all p i =>
    rw [needBallots] at a
    have b (x) (m : V.mem x A) :
        atVote M G (push x r₀) p ↔ Sat E Z' (push (val x) (val ∘ r₀)) p := by
      have u : val ∘ push x r₀ = push (val x) (val ∘ r₀) := by
        funext j
        cases j <;> rfl
      rw [←u]
      exact i (by rintro (_|n); exact m; exact s n) a.2.2
    rw [h.quantify s a.1.1 a.1.2 a.2.1,Sat]
    constructor
    · intro l z m
      obtain ⟨x,y,rfl⟩ := (k.domain _).mp m
      exact (b x y).mp (l x y)
    exact fun l x y => (b x y).mpr (l _ ((k.domain _).mpr ⟨x,y,rfl⟩))

theorem needList (V : ZFCModel.{0}) (l : List Formula) :
    Needs V (fun A => ∀ φ ∈ l, needBallots V φ A) := by
  induction l with
  | nil => exact ⟨[],fun _ _ _ i => (List.not_mem_nil i).elim⟩
  | cons a l ih =>
    apply ((ballots V a).both ih).gives
    intro A d φ i
    rcases List.mem_cons.mp i with rfl|j
    · exact d.1
    exact d.2 _ j

end IU13B2.Dyadic.InternalTree.Loom
