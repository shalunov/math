import RelayTerm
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

def literalTags (V : ZFCModel.{0}) (o X s : V.obj) :=
  ∀ z, V.mem z s → ∃ i, V.mem i o ∧ ∃ k, V.mem k o ∧
    ∃ a, V.mem a X ∧ ∃ b, V.mem b X ∧ z = tag V i k a b

theorem ciLiteral (o X s : Nat) : codesIn (fun V _ r => literalTags V (r o) (r X) (r s)) :=
  ciBall s (ciBex (o+1) (ciBex (o+2) (ciBex (X+3) (ciBex (X+4) (ciTag 4 3 2 1 0)))))

theorem same_tags (W : Stock V) (h : V.isTrans U) (x : Portion V U (C V) X) (m : V.mem s U) :
    literalTags V V.omega X s ↔ V.sub s W.tags := by
  constructor
  · intro t z i
    obtain ⟨_,a,_,b,_,c,_,d,u⟩ := t _ i
    exact (W.table _).mpr ⟨_,_,_,_,a,b,((x _).mp c).2,((x _).mp d).2,u⟩
  intro t z i
  obtain ⟨_,_,_,_,a,b,c,d,rfl⟩ := (W.table _).mp (t _ i)
  obtain ⟨e,g⟩ := row_components h m i
  exact ⟨_,a,_,b,_,(x _).mpr ⟨e,c⟩,_,(x _).mpr ⟨g,d⟩,rfl⟩

def stemShelf (V : ZFCModel.{0}) (H o X S : V.obj) :=
  ∀ s, V.mem s H → (V.mem s S ↔
    (literalTags V o X s ∧ insideFinite V H o s) ∧ Stem V o X s)

def handShelf (V : ZFCModel.{0}) (H o X K : V.obj) :=
  ∀ s, V.mem s H → (V.mem s K ↔ V.sub s X ∧ insideFinite V H o s)

def shelves (V : ZFCModel.{0}) (H o _z : V.obj) :=
  ∀ X, V.mem X H → (∀ x, V.mem x H → (V.mem x X ↔ V.sub x o)) →
    (∃ S, V.mem S H ∧ stemShelf V H o X S) ∧
    (∃ K, V.mem K H ∧ handShelf V H o X K)

theorem shelves_code : portableLaw shelves :=
  ciAll (ciImp (ciAll (ciIff (ciMem 0 1) (ciSub 0 2)))
    (ciAnd (ciSome (ciAll (ciIff (ciMem 0 1)
      (ciAnd (ciAnd (ciLiteral 3 2 0) (ciFinite 3 0)) (ciStem 3 2 0)))))
    (ciSome (ciAll (ciIff (ciMem 0 1) (ciAnd (ciSub 0 2) (ciFinite 3 0)))))))

theorem shelf_stems (W : Stock V) (h : FirstTrace.Fragment V H) (x : Portion V H (C V) X)
    (d : V.mem S H) (e : stemShelf V H V.omega X S) : ValidStems W S := by
  have v (s) (m : V.mem s H) := (e s m).trans
    (and_congr (((and_congr (same_tags W h.transitive x m)
      (inside_finite h m))).trans (W.stemsets _).symm) (same_stem h x m))
  intro s
  constructor
  · intro i
    exact (v _ (h.transitive _ d _ i)).mp i
  intro i
  obtain ⟨_,l⟩ := valid_stems_exist W
  exact (v _ (valid_inside h l ((l _).mpr i))).mpr i

end IU13B2.Dyadic.InternalTree.Loom
