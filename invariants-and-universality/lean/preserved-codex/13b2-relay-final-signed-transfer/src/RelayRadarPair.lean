import RelayLedgerAnswer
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

def jointly (O : IU11121.Forcing.Order V.toSets) (p q : V.obj) :=
  ∃ r, Refines O r p ∧ Refines O r q

def separatesPair (V : ZFCModel.{0}) (L p q r : V.obj) :=
  (V.atPair L r p ∧ V.atPair L r q) ∨
    (¬ ∃ s, V.atPair L s r ∧ V.atPair L s p) ∨
    (¬ ∃ s, V.atPair L s r ∧ V.atPair L s q)

theorem pair_dense (M : Presentation O) (p q : V.obj) :
    ∃ D, DenseOn V M.carrier M.edges D ∧ ∀ r, V.mem r D → separatesPair V M.edges p q r := by
  obtain ⟨D,d⟩ := V.cut M.carrier (push M.edges (push p (V.env q)))
    (fun s => separatesPair V (s 1) (s 2) (s 3) (s 0)) (by unfold separatesPair; int16410)
  change ∀ r, V.mem r D ↔ V.mem r M.carrier ∧ separatesPair V M.edges p q r at d
  refine ⟨D,⟨fun _ h => ((d _).mp h).1,?_⟩,fun _ h => ((d _).mp h).2⟩
  intro r k
  by_cases a : jointly O r p
  · obtain ⟨v,w,u⟩ := a
    by_cases b : jointly O v q
    · obtain ⟨t,i,j⟩ := b
      exact ⟨t,(d _).mpr ⟨(M.valid _).mpr i.1,.inl ⟨(M.edge _ _).mpr (i.trans u),(M.edge _ _).mpr j⟩⟩,
        (M.edge _ _).mpr (i.trans w)⟩
    exact ⟨v,(d _).mpr ⟨(M.valid _).mpr w.1,.inr (.inr fun ⟨_,h,l⟩ =>
      b ⟨_,(M.edge _ _).mp h,(M.edge _ _).mp l⟩)⟩,(M.edge _ _).mpr w⟩
  exact ⟨r,(d _).mpr ⟨k,.inr (.inl fun ⟨_,h,l⟩ =>
    a ⟨_,(M.edge _ _).mp h,(M.edge _ _).mp l⟩)⟩,(graph_order M).refl _ k⟩

theorem generic_joint (M : Presentation O) (non : ∃ p, O.valid p)
    (valid : ∀ p ∈ G, O.valid p)
    (up : ∀ p ∈ G, ∀ q, Refines O p q → q ∈ G)
    (pair : ∀ p ∈ G, ∀ q ∈ G, jointly O p q)
    (meets : ∀ D, DenseOn V M.carrier M.edges D → ∃ p, V.mem p D ∧ p ∈ G) :
    Generic O G := by
  obtain ⟨p,a⟩ := non
  obtain ⟨_,_,k⟩ := meets M.carrier ⟨fun _ => id,fun _ m => ⟨_,m,(graph_order M).refl _ m⟩⟩
  refine meets_generic M ⟨fun _ m => (M.valid _).mpr (valid _ m),⟨_,k⟩,
    fun _ _ i _ j => up _ i _ ((M.edge _ _).mp j),?_,meets⟩
  intro x y i j
  obtain ⟨D,d,u⟩ := pair_dense M x y
  obtain ⟨r,r₀,t⟩ := meets D d
  rcases u _ r₀ with ⟨m,h⟩|m|h
  · exact ⟨_,t,m,h⟩
  · obtain ⟨_,b,c⟩ := pair _ t _ i
    exact (m ⟨_,(M.edge _ _).mpr b,(M.edge _ _).mpr c⟩).elim
  obtain ⟨_,b,c⟩ := pair _ t _ j
  exact (h ⟨_,(M.edge _ _).mpr b,(M.edge _ _).mpr c⟩).elim

end IU13B2.Dyadic.InternalTree.Loom
