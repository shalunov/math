import ReflectionMix
import ReflectionUltra
import Mathlib.ModelTheory.Satisfiability

/-! §16.3.2, lines 3190–3211. The name is given by Boolean truth
tables on mixed elements, with the laws of a structure required only
below p. Its presentation set X need not have size at most κ. -/
noncomputable section
namespace IU1632
open FirstOrder FirstOrder.Language Cardinal
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p : B}

/-- Boolean name for a first-order structure below p. The coordinates X
can repeat elements. Equality of indices implies equality of elements.
An operation returns a name for its value, unique up to Boolean equality. -/
structure Host (L : Language.{u,u}) (p : B) where
  X : Type u
  E : Index B X → Index B X → B
  op : ∀ {n}, L.Functions n → (Fin n → Index B X) → Index B X
  R : ∀ {n}, L.Relations n → (Fin n → Index B X) → B
  indexEq : ∀ x y, x.agree y ⊓ p ≤ E x y
  sym : ∀ x y, E x y ⊓ p ≤ E y x
  tr : ∀ x y z {b : B}, b ≤ p → b ≤ E x y → b ≤ E y z → b ≤ E x z
  opEq : ∀ {n} (f : L.Functions n) x y {b : B}, b ≤ p →
    (∀ i, b ≤ E (x i) (y i)) → b ≤ E (op f x) (op f y)
  relEq : ∀ {n} (r : L.Relations n) x y {b : B}, b ≤ p →
    (∀ i, b ≤ E (x i) (y i)) → b ≤ R r x → b ≤ R r y

/-- The first quotient in the statement identifies partitions modulo U. -/
def indexSetoid (U : Ultra B) (K : Type u) : Setoid (Index B K) where
  r x y := U.holds (x.agree y)
  iseqv := {
    refl := fun x => by rw [Index.agree_self]; exact U.top
    symm := fun {x y} h => by rw [Index.agree_symm]; exact h
    trans := fun {x y z} h k => U.up (x.agree_trans y z) (U.meet h k) }

def SmallQuotient (K : Type u) (U : Ultra B) : Prop :=
  #(Quotient (indexSetoid U K)) ≤ #K

namespace Host
variable (H : Host L p)

/-- Extend by a singleton structure with false relations off p. -/
def eqV (x y : Index B H.X) : B := p ⇨ H.E x y

def relV {n} (r : L.Relations n) (x : Fin n → Index B H.X) : B := p ⊓ H.R r x

theorem fromIndex (x y) : x.agree y ≤ H.eqV x y :=
  le_himp_iff.mpr (H.indexEq x y)

theorem refl (x) : H.eqV x x = ⊤ :=
  top_unique ((x.agree_self).symm.le.trans (H.fromIndex x x))

theorem symm (x y) : H.eqV x y ≤ H.eqV y x := by
  apply le_himp_iff.mpr
  exact (le_inf (le_himp_iff.mp le_rfl) inf_le_right).trans (H.sym x y)

theorem trans {b : B} {x y z} (h : b ≤ H.eqV x y) (k : b ≤ H.eqV y z) :
    b ≤ H.eqV x z :=
  le_himp_iff.mpr (H.tr x y z inf_le_right (le_himp_iff.mp h) (le_himp_iff.mp k))

theorem op_congr {b : B} {n} (f : L.Functions n) {x y : Fin n → Index B H.X}
    (h : ∀ i, b ≤ H.eqV (x i) (y i)) : b ≤ H.eqV (H.op f x) (H.op f y) :=
  le_himp_iff.mpr (H.opEq f x y inf_le_right fun i => le_himp_iff.mp (h i))

theorem rel_congr {b : B} {n} (r : L.Relations n) {x y : Fin n → Index B H.X}
    (h : ∀ i, b ≤ H.eqV (x i) (y i)) (hx : b ≤ H.relV r x) : b ≤ H.relV r y := by
  have hp : b ≤ p := hx.trans inf_le_left
  exact le_inf hp (H.relEq r x y hp (fun i =>
    (le_inf le_rfl hp).trans (le_himp_iff.mp (h i))) (hx.trans inf_le_right))

/-- Boolean value of surjectivity, with repetition allowed. -/
def onto {K : Type u} (e : K → Index B H.X) : B := ⨅ x, ⨆ i, H.eqV (e i) x

/-- p forces a surjection from the nonempty ground K onto this host. -/
def small (K : Type u) : Prop := p ≤ ⨆ e : K → Index B H.X, H.onto e

/-- Choose a single enumeration by mixing the possible enumerations on
the pieces deciding them. No ground enumeration is assumed. -/
theorem enumerate (hp : ⊥ < p) (hs : H.small K) :
    ∃ e : K → Index B H.X, ∀ x, p ≤ ⨆ i, H.eqV (e i) x := by
  have : Nonempty (K → Index B H.X) := by
    by_contra h
    exact hp.not_ge (hs.trans (iSup_le fun e => (h ⟨e⟩).elim))
  obtain ⟨a, ha⟩ := Index.select (H.onto (K := K)) hs
  let e (i : K) := a.mix (fun t => t i)
  refine ⟨e, fun x => ?_⟩
  calc
    p = ⨆ t, p ⊓ a.piece t := by rw [← inf_iSup_eq, a.total, inf_top_eq]
    _ ≤ _ := by
      refine iSup_le fun t => ?_
      have ht : p ⊓ a.piece t ≤ ⨆ i, H.eqV (t i) x :=
        (ha t).trans (iInf_le _ x)
      refine (le_inf (show p ⊓ a.piece t ≤ a.piece t from inf_le_right) ht).trans ?_
      rw [inf_iSup_eq]
      exact iSup_le fun i => le_iSup_of_le i
        (H.trans (inf_le_left.trans ((a.mix_at (fun s => s i) t).trans (H.fromIndex _ _)))
          inf_le_right)

def setoid (U : Ultra B) : Setoid (Index B H.X) where
  r x y := U.holds (H.eqV x y)
  iseqv := {
    refl := fun x => by rw [H.refl]; exact U.top
    symm := fun {x y} h => U.up (H.symm x y) h
    trans := fun {x y z} h k => U.up
      (H.trans (y := y) inf_le_left inf_le_right) (U.meet h k) }

abbrev Ground (U : Ultra B) := Quotient (H.setoid U)

def cls (U : Ultra B) (x : Index B H.X) : H.Ground U := Quotient.mk _ x

theorem cls_eq (U : Ultra B) (x y) :
    H.cls U x = H.cls U y ↔ U.holds (H.eqV x y) := Quotient.eq

theorem nonempty [Nonempty K] (hp : ⊥ < p) (hs : H.small K) :
    Nonempty (Index B H.X) :=
  ⟨(H.enumerate hp hs).choose (Classical.arbitrary K)⟩

/-- Mixed indices for the enumeration surject onto the further quotient. -/
theorem card_ground [Nonempty K] (hp : ⊥ < p) (hs : H.small K)
    {U : Ultra B} (hu : U.holds p) (hk : SmallQuotient K U) :
    #(H.Ground U) ≤ #K := by
  obtain ⟨e, he⟩ := H.enumerate hp hs
  have atPiece (a : Index B K) (i : K) : a.piece i ≤ H.eqV (a.mix e) (e i) :=
    (a.mix_at e i).trans (H.fromIndex _ _)
  have respects (a b : Index B K) (h : (indexSetoid U K).r a b) :
      H.cls U (a.mix e) = H.cls U (b.mix e) := by
    apply (H.cls_eq U _ _).mpr
    refine U.up (show a.agree b ≤ _ from ?_) h
    exact iSup_le fun i => H.trans (inf_le_left.trans (atPiece a i))
      (inf_le_right.trans ((atPiece b i).trans (H.symm _ _)))
  let g : Quotient (indexSetoid U K) → H.Ground U :=
    Quotient.lift (fun a => H.cls U (a.mix e)) respects
  refine (mk_le_of_surjective (f := g) ?_).trans hk
  refine Quotient.forall.mpr fun x => ?_
  obtain ⟨a, ha⟩ := Index.select _ (he x)
  refine ⟨Quotient.mk _ a, (H.cls_eq U _ _).mpr (U.up ?_ hu)⟩
  calc
    p = ⨆ i, p ⊓ a.piece i := by rw [← inf_iSup_eq, a.total, inf_top_eq]
    _ ≤ _ := iSup_le fun i => H.trans (inf_le_right.trans (atPiece a i)) (ha i)

/-- Interpret the relation and function symbols on the quotient. -/
instance pre (U : Ultra B) : L.Prestructure (H.setoid U) where
  toStructure := {
    funMap := H.op
    RelMap := fun r x => U.holds (H.relV r x) }
  fun_equiv := by
    intro n f x y h
    have hxy : ∀ i, U.holds (H.eqV (x i) (y i)) := h
    exact U.up (H.op_congr f (x := x) (y := y) (fun i => iInf_le _ i))
      (U.finite _ hxy)
  rel_equiv := by
    intro n r x y h
    have hxy : ∀ i, U.holds (H.eqV (x i) (y i)) := h
    have hyx : ∀ i, U.holds (H.eqV (y i) (x i)) :=
      fun i => U.up (H.symm _ _) (hxy i)
    have step (v w : Fin n → Index B H.X) (hvw : ∀ i, U.holds (H.eqV (v i) (w i)))
        (hv : U.holds (H.relV r v)) : U.holds (H.relV r w) :=
      U.up (H.rel_congr r (x := v) (y := w) (fun i => inf_le_left.trans (iInf_le _ i))
        inf_le_right) (U.meet (U.finite _ hvw) hv)
    exact propext ⟨step x y hxy, step y x hyx⟩

theorem op_ground (U : Ultra B) {n} (f : L.Functions n) (x : Fin n → Index B H.X) :
    Structure.funMap f (H.cls U ∘ x) = H.cls U (H.op f x) :=
  funMap_quotient_mk' (H.setoid U) f x

theorem rel_ground (U : Ultra B) {n} (r : L.Relations n) (x : Fin n → Index B H.X) :
    Structure.RelMap r (H.cls U ∘ x) ↔ U.holds (H.relV r x) :=
  relMap_quotient_mk' (H.setoid U) r x

end Host
end IU1632

#print axioms IU1632.Host.enumerate
#print axioms IU1632.Host.card_ground
#print axioms IU1632.Host.op_ground
#print axioms IU1632.Host.rel_ground
