import RelayInternalTruth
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

theorem want_ground (V : ZFCModel.{0}) : Needs V (fun A => ∀ H, keepsChecks V H A) := by
  have a := needsFour (V := V) (fun P x _ _ u => Checked V P x u) (dChecked V 1 2 0)
  have b := needsFour (V := V) (CheckDown V)
    ((dChecked V 1 3 0).both (D.atPair V 2 0 4))
  have d := needsFour (V := V) (fun P x w _ y => GroundChild V P x w y)
    ((D.atom V 0 2).both (dChecked V 1 0 3))
  apply (a.both (b.both d)).gives
  rintro A ⟨i,j,k⟩ H P p
  refine ⟨fun x u => i _ _ _ _ p u p u (labels_total V P x),?_,?_⟩
  · rintro _ x y z h m n ⟨w,_,r⟩
    exact j _ _ _ _ p h m n ⟨w,r⟩
  rintro x y h m ⟨w,_,r⟩
  exact k _ _ _ _ p h m m ⟨w,r⟩

theorem dense_holds (s : Nat → V.obj) :
    ownDense.holds V.mem s ↔ DenseOn V (s 0) (s 1) (s 2) := by
  unfold ownDense
  rw [holds_both]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  rw [holds_ex]
  apply exists_congr
  intro q
  rw [holds_both]
  exact and_congr Iff.rfl (holds_entry _ _ V.laws _ _ _)

theorem InnerHull.dense (h : InnerHull V l X A U f) (i : ownDense ∈ l) :
    Collapse V X A U f [ownDense] := by
  have b := h.c.hull
  refine ⟨⟨b.inside,b.count,b.nat,b.pairs,b.elements,b.ext,?_⟩,h.c.graph⟩
  intro ψ m s d
  rw [List.mem_singleton.mp m]
  exact (h.honest _ i s d).trans ((dense_holds s).trans (inside_dense h.transitive s
    (b.inside _ (d 0)) (b.inside _ (d 1)) (b.inside _ (d 2))).symm)

end IU13B2.Dyadic.InternalTree.Loom
