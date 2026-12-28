import RelayRankOracle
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

def refuses (V : ZFCModel.{0}) (φ : Formula) (t x : V.obj) :=
  ∃ r, r = V.ordered x t ∧ ¬ overTuple V r φ

theorem refuses_def (V : ZFCModel.{0}) (φ : Formula) (t x : Nat) :
    V.D (fun s => refuses V φ (s t) (s x)) := by
  unfold refuses
  apply D.some
  exact (D.orderedEq V 0 (x+1) (t+1)).both (over_tuple_def V φ 0).neg

def shields (V : ZFCModel.{0}) (l : List Formula) (X Y : V.obj) :=
  ∀ φ ∈ l, ∀ t, V.mem t X → (∃ x, refuses V φ t x) → ∃ x, V.mem x Y ∧ refuses V φ t x

theorem shields_def (V : ZFCModel.{0}) (l : List Formula) : stepCoded V (shields V l) := by
  intro X Y
  induction l with
  | nil => exact (D.equal V X X).congr fun _ => iff_of_true rfl (fun _ i => (List.not_mem_nil i).elim)
  | cons φ l ih =>
    have h : V.D (fun s => ∀ t, V.mem t (s X) → (∃ x, refuses V φ t x) →
        ∃ x, V.mem x (s Y) ∧ refuses V φ t x) := by
      repeat first | apply refuses_def | apply D.atom | apply D.every | apply D.imp | apply D.some | apply D.both
    exact (h.both ih).congr fun _ => by simp only [shields,List.forall_mem_cons]

theorem shield_grow (u : shields V l X Y) (h : V.sub Y Z) : shields V l X Z := by
  intro φ a t b k
  obtain ⟨x,n,e⟩ := u φ a t b k
  exact ⟨x,h _ n,e⟩

theorem joint_upper (V : ZFCModel.{0}) (X Y : V.obj) :
    ∃ U, V.sub X U ∧ V.sub Y U := by
  refine ⟨V.sUnion (V.pair X Y),?_,?_⟩
  · exact fun _ n => (V.laws.union_spec _ _).mpr ⟨X,(V.laws.pair_spec _ _ _).mpr (.inl rfl),n⟩
  exact fun _ n => (V.laws.union_spec _ _).mpr ⟨Y,(V.laws.pair_spec _ _ _).mpr (.inr rfl),n⟩

theorem shields_bound (V : ZFCModel.{0}) (l : List Formula) (X : V.obj) :
    ∃ Y, shields V l X Y := by
  induction l with
  | nil => exact ⟨V.empty,fun _ i => (List.not_mem_nil i).elim⟩
  | cons φ l ih =>
    obtain ⟨Y,h⟩ := ih
    obtain ⟨Z,z⟩ := ground_internal_witness_bound (ground_transitive_cover V)
      (R := fun _ t x => refuses V φ t x) (fun _ => refuses_def V φ) (V.env X) X
    obtain ⟨U,m,n⟩ := joint_upper V Y Z
    refine ⟨U,?_⟩
    intro ψ k t b q
    rcases List.mem_cons.mp k with rfl|j
    · obtain ⟨x,d,e⟩ := z _ b q
      exact ⟨x,n _ d,e⟩
    exact shield_grow h m _ j _ b q

end IU13B2.Dyadic.InternalTree.Loom
