import RelayParameters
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

theorem uniform_queries (h : Universe V k χ H) (J : Ter V)
    (d : ∀ a b c i, V.D (fun s => J (s a) (s b) (s c) (s i))) :
    Enough V H (uniformly V (fun P L => querySets V H P L J)) := by
  have e := find3 V H (fun h p l x z => ∀ q, V.mem q z ↔ V.mem q p ∧ J h l x q) H (by
    intro h p l x z
    apply D.every; apply D.iff; apply D.atom; apply D.both; apply D.atom; apply d)
  apply e.apply
  intro A s w t P L i j x a
  obtain ⟨_,r⟩ := V.cut P (push H (push L (V.env x)))
    (fun e => J (e 1) (e 2) (e 3) (e 0)) (d 1 2 3 0)
  exact w t _ _ _ i j a ⟨_,h.subset (s _ i) (fun _ z => ((r _).mp z).1),r⟩

theorem uniform_local (h : Universe V k χ H) (φ : Formula) :
    Enough V H (uniformly V (fun P L => localQueries V H P L φ)) := by
  have q (a) := uniform_queries h (posOrNeg V a) (dPosOrNeg V a)
  induction φ with
  | eq | mem | bot => exact Enough.base fun _ _ _ _ _ _ _ => trivial
  | imp a b i j =>
    apply (((q a).both (q b)).both (i.both j)).apply
    intro A _ w t P L u v
    exact ⟨w.1.1 t P L u v,w.1.2 t P L u v,w.2.1 t P L u v,w.2.2 t P L u v⟩
  | all a i =>
    have d := uniform_queries h (allOrCounter V a) (dAllOrCounter V a)
    have e := find3 V H (localCounter V a) H (dLocalCounter V a)
    apply (((q a).both d).both (e.both i)).apply
    intro A _ w t P L u v
    exact ⟨w.1.1 t P L u v,w.1.2 t P L u v,fun x p => w.2.1 t L x p v,w.2.2 t P L u v⟩

def prefixQueries (V : ZFCModel.{0}) (H : V.obj) (l : List Formula) (A : V.obj) :=
  ∀ P L, V.mem P A → V.mem L A → NameCuts V H P L A ∧
    ∀ φ ∈ l, preparedQuery V H P L φ A

theorem prefix_requests (h : Universe V k χ H) (l : List Formula) :
    Enough V H (prefixQueries V H l) := by
  induction l with
  | nil =>
    apply ((tuples h).both (uniform_name_cuts h)).apply
    exact fun _ _ w P L a b => ⟨w.2 w.1 P L a b,fun _ z => (List.not_mem_nil z).elim⟩
  | cons a l ih =>
    have d := uniform_queries h (posOrNeg V a) (dPosOrNeg V a)
    apply (((tuples h).both ih).both (d.both (uniform_local h a))).apply
    intro A _ w P L i j
    have k := w.1.2 P L i j
    refine ⟨k.1,?_⟩
    intro φ m
    rcases List.mem_cons.mp m with rfl|z
    · exact ⟨w.2.1 w.1.1 P L i j,w.2.2 w.1.1 P L i j⟩
    exact k.2 φ z

end IU13B2.Dyadic.InternalTree.Loom
