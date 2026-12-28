import RelayHonestClosure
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

def reachesCut (V : ZFCModel.{0}) (Q L A : V.obj) :=
  ∀ p, V.mem p Q → V.mem p A → ∃ q, V.atPair L q p ∧ Reading.Master V Q L A q

theorem honest_route (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (j : V.mem J V.omegaTwo) :
    ∃ H g, ∀ X A U f, ∀ l : List Formula, InnerHull V l X A U f →
      followsRules V A → V.mem H A → V.mem g A → V.mem J A → reachesCut V Q L A := by
  obtain ⟨pool,data⟩ := Rise.supplies V P
  let xs := [P,V.omegaTwo,pool,Q]
  obtain ⟨k,χ,H,h,i,_⟩ := universe_above V (dataSet V V.empty xs)
  have v (x) (q : x ∈ xs) := h.transitive _ i x ((data_iff _).mpr (.inr (.inr q)))
  have w := h.transitive _ i V.omega ((data_iff _).mpr (.inr (.inl rfl)))
  have r := proper_rule sys h (v P (by simp [xs])) (v V.omegaTwo (by simp [xs]))
    (v pool (by simp [xs])) data
  obtain ⟨g,u,o⟩ := r
  refine ⟨H,g,?_⟩
  intro X A U f l b a m n j'
  obtain ⟨B,z⟩ := V.cut A (V.env H) (fun s => V.mem (s 0) (s 1)) (D.atom V 0 1)
  change ∀ x, V.mem x B ↔ V.mem x A ∧ V.mem x H at z
  have s : V.sub B H := fun x y => ((z x).mp y).2
  have t : V.sub B A := fun x y => ((z x).mp y).1
  have cc : Closed V H g B := by
    refine ⟨fun _ y => y,fun x y z' p q i' e => (z _).mpr ⟨?_,i'⟩⟩
    exact a b.c.hull.nat b.c.hull.digits H g m n u x y z' (t _ p) (t _ q) (s _ p) (s _ q) i' e
  have e := o B s cc (ZFCModel.trans (sub_bound t) b.c.hull.count) ((z _).mpr ⟨b.c.hull.nat,w⟩)
  have i₀ := Rise.every_cut sys e j
    ((z _).mpr ⟨j',h.transitive _ (v V.omegaTwo (by simp [xs])) _ j⟩)
  intro p y d
  have k₀ := v Q (by simp [xs])
  obtain ⟨q,r,m₀,r₀⟩ := i₀ Q c p y ((z _).mpr ⟨d,h.transitive _ k₀ _ y⟩)
  refine ⟨q,r,m₀,?_⟩
  intro D₁ d₀ d₁ b' w' s'
  obtain ⟨y',a',i',x'⟩ := r₀ D₁ ((z _).mpr ⟨d₀,h.subset k₀ d₁.1⟩) d₁ b' w' s'
  exact ⟨y',t _ a',i',x'⟩

end IU13B2.Dyadic.InternalTree.Loom
