import RelaySecond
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

def predicts (V : ZFCModel.{0}) (L t x y : V.obj) :=
  ∃ i p, x = V.ordered i p ∧ Interpret V L (Arg V t i y) (entry 0 1 2) p

theorem dPredicts (V : ZFCModel.{0}) (L t x y : Nat) :
    V.D (fun r => predicts V (r L) (r t) (r x) (r y)) := by
  unfold predicts
  repeat first | apply dArg | apply ZFCModel.D.orderedEq | apply ZFCModel.D.some | apply ZFCModel.D.both

theorem second_component (i : V.atPair x a b) : V.mem b (V.sUnion (V.sUnion x)) :=
  (V.laws.union_spec _ _).mpr ⟨V.pair a b,(V.laws.union_spec _ _).mpr
    ⟨V.ordered a b,i,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem choice_pool (h : Universe V k χ H) (m : V.mem X H) (p : V.mem P H)
    (L t : V.obj) : ∃ B, V.mem B H ∧ ∀ i q, V.mem i X → V.mem q P →
    (∃ y, V.mem y H ∧ Interpret V L (Arg V t i y) (entry 0 1 2) q) →
      ∃ y, V.mem y B ∧ Interpret V L (Arg V t i y) (entry 0 1 2) q := by
  obtain ⟨Y,b⟩ := V.cartesian X P
  obtain ⟨R,d⟩ := V.relate Y H (push H (push L (V.env t)))
    (fun s => (∃ a, V.mem a (s 2) ∧ predicts V (s 3) (s 4) (s 0) a) →
      predicts V (s 3) (s 4) (s 0) (s 1))
    (by repeat first | apply dPredicts | apply ZFCModel.D.atom | apply ZFCModel.D.both |
      apply ZFCModel.D.some | apply ZFCModel.D.imp)
  change V.Rel Y H R (fun x y => (∃ a, V.mem a H ∧ predicts V L t x a) → predicts V L t x y) at d
  obtain ⟨f,u,v⟩ := select d (by
    intro x _
    by_cases i : ∃ a, V.mem a H ∧ predicts V L t x a
    · obtain ⟨a,o,r⟩ := i
      exact ⟨_,o,fun _ => r⟩
    exact ⟨_,p,fun e => (i e).elim⟩)
  have a := small_map h (InternalTree.small_product h m p b) u (fun _ i => (u.2 _ i).1)
  refine ⟨_,InternalTree.small_union h (InternalTree.small_union h a),?_⟩
  rintro i q j n ⟨y,l,z⟩
  have c := (b _).mpr ⟨_,_,j,n,rfl⟩
  obtain ⟨x,r,e,g⟩ := v _ c ⟨_,l,i,q,rfl,z⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact ⟨_,second_component (u.2 _ c).2,g⟩

end IU13B2.Dyadic.InternalTree.Loom
