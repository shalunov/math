import IUActualIndiscernibleTermWellFounded
import IUActualIndiscernibleNamedBoundReadback

/-!
# Transitive collapse of the ordinal-indexed term hull

The collapse step in §13.B.4, geo:card-l:initial. All term indices, parameters
and symbols are small in the universe of X. The input structure still has
the actual member subtype of X as its carrier.
-/

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open IndiscernibleTerms

universe u
noncomputable section

variable {L : Language.{u, u}} {P : Type u}

/-- A binary symbol witnessing symmetric difference in the original structure. -/
def Separates (X : ZFSet.{u}) [L.Structure ↥X] (s : L.Functions 2) : Prop :=
  ∀ x y : X, x ≠ y →
    Xor ((funMap s ![x, y]).val ∈ x.val) ((funMap s ![x, y]).val ∈ y.val)

variable {X : ZFSet.{u}} [L.Structure ↥X] (B : Bank L X P) {a γ : Ordinal.{u}}
  {s : L.Functions 2}

namespace IndiscernibleTerms.Bank

/-- Only three terms need to be realized together. -/
theorem mem_ext (hs : Separates X s) (x y : B.Model a) :
    (∀ z, B.Mem a z x ↔ B.Mem a z y) → x = y := by
  refine Quotient.inductionOn₂ x y ?_
  intro t r h
  let w := s.apply₂ t r
  obtain ⟨f, -, H⟩ := B.simultaneous ![t, r, w]
  refine (B.eq_iff t r).2 ((H 0 1).1.mpr ?_)
  change B.eval f t = B.eval f r
  by_contra hne
  have hw := h (Quotient.mk _ w)
  rw [B.mem_iff, B.mem_iff] at hw
  have hm : (B.eval f w).val ∈ (B.eval f t).val ↔ (B.eval f w).val ∈ (B.eval f r).val :=
    (H 2 0).2.symm.trans (hw.trans (H 2 1).2)
  have ew : B.eval f w = funMap s ![B.eval f t, B.eval f r] := Term.realize_functions_apply₂
  rw [ew] at hm
  exact (xor_iff_not_iff _ _).mp (hs _ _ hne) hm

/-- The image of the actual predecessors, by recursion on the checked relation. -/
def collapse : B.Model a → ZFSet.{u} :=
  (IUActualIndiscernibleTermWellFounded B a).fix fun x prev =>
    ZFSet.range fun y : {y // B.Mem a y x} => prev y.val y.property

theorem mem_collapse (z : ZFSet.{u}) (x : B.Model a) :
    z ∈ B.collapse x ↔ ∃ y, B.Mem a y x ∧ B.collapse y = z := by
  unfold collapse
  rw [WellFounded.fix_eq, ZFSet.mem_range]
  exact ⟨fun ⟨y, hy⟩ => ⟨y.val, y.property, hy⟩, fun ⟨y, h, hy⟩ => ⟨⟨y, h⟩, hy⟩⟩

theorem collapse_injective (hs : Separates X s) :
    Function.Injective (B.collapse (a := a)) := by
  intro x
  induction x using (IUActualIndiscernibleTermWellFounded B a).induction with
  | h x ih =>
    intro y e
    apply B.mem_ext hs
    intro z
    constructor
    · intro hz
      have m := (B.mem_collapse _ x).2 ⟨z, hz, rfl⟩
      rw [e] at m
      obtain ⟨w, hw, he⟩ := (B.mem_collapse _ y).1 m
      exact (ih z hz he.symm).symm ▸ hw
    · intro hz
      have m := (B.mem_collapse _ y).2 ⟨z, hz, rfl⟩
      rw [← e] at m
      obtain ⟨w, hw, he⟩ := (B.mem_collapse _ x).1 m
      exact ih w hw he ▸ hw

theorem collapse_mem_iff (hs : Separates X s) (x y : B.Model a) :
    B.collapse x ∈ B.collapse y ↔ B.Mem a x y := by
  rw [B.mem_collapse]
  exact ⟨fun ⟨z, hz, e⟩ => B.collapse_injective hs e ▸ hz, fun h => ⟨x, h, rfl⟩⟩

def hull (a : Ordinal.{u}) : ZFSet.{u} := ZFSet.range (B.collapse (a := a))

theorem hull_transitive (a : Ordinal.{u}) : (B.hull a).IsTransitive := by
  intro x hx z hz
  obtain ⟨q, rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨p, -, rfl⟩ := (B.mem_collapse z q).mp hz
  exact ZFSet.mem_range_self p

def collapseIso (hs : Separates X s) (a : Ordinal.{u}) :
    B.Mem a ≃r fun x y : B.hull a => x.val ∈ y.val where
  toEquiv := Equiv.ofBijective
    (fun q => ⟨B.collapse q, ZFSet.mem_range_self q⟩)
    ⟨fun _ _ e => B.collapse_injective hs (congrArg Subtype.val e), by
      intro z
      obtain ⟨q, hq⟩ := ZFSet.mem_range.mp z.property
      exact ⟨q, Subtype.ext hq⟩⟩
  map_rel_iff' := B.collapse_mem_iff hs _ _

theorem collapseIso_val (hs : Separates X s) (q : B.Model a) :
    (B.collapseIso hs a q).val = B.collapse q := rfl

/-- At each smaller bound, restrict the original names and apply readback
again. This requires no transitivity assumption on the quotient relation. -/
theorem collapse_named_le (a : Ordinal.{u}) (name : γ.ToType → P)
    (hn : ∀ i, (B.param (name i)).val = (i : Ordinal).toZFSet) (δ : Ordinal.{u}) :
    δ ≤ γ → ∀ b, (B.param b).val = δ.toZFSet → B.collapse (B.named a b) = δ.toZFSet := by
  induction δ using (wellFounded_lt (α := Ordinal.{u})).induction with
  | h δ ih =>
    intro hδ b hb
    let nm (i : δ.ToType) := name (Ordinal.ToType.mk ⟨i, lt_of_lt_of_le i.toOrd.property hδ⟩)
    have hn' (i : δ.ToType) : (B.param (nm i)).val = (i : Ordinal).toZFSet := by
      unfold nm
      rw [hn]
      simp only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
    have step (i : δ.ToType) : B.collapse (B.named a (nm i)) = (i : Ordinal).toZFSet := by
      have hi : (i : Ordinal) < δ := i.toOrd.property
      exact ih _ hi (hi.le.trans hδ) _ (hn' i)
    apply ZFSet.ext
    intro z
    rw [B.mem_collapse, Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨i, rfl, -⟩ := (B.mem_named_iff b nm hb hn' q).mp hq
      exact ⟨i, i.toOrd.property, (step i).symm.trans e⟩
    · rintro ⟨η, hη, rfl⟩
      let i : δ.ToType := Ordinal.ToType.mk ⟨η, hη⟩
      refine ⟨B.named a (nm i), B.named_mem_bound a b nm hb hn' i, (step i).trans ?_⟩
      change (Ordinal.ToType.mk.symm i).val.toZFSet = _
      simp only [i, OrderIso.symm_apply_apply]

theorem collapse_named_zero (a : Ordinal.{u}) (b : P)
    (hb : (B.param b).val = (0 : Ordinal.{u}).toZFSet) : B.collapse (B.named a b) = ∅ := by
  apply ZFSet.ext
  intro z
  rw [B.mem_collapse]
  exact ⟨fun ⟨q, hq, _⟩ => (B.not_mem_named_zero b hb q hq).elim,
    fun h => (ZFSet.notMem_empty z h).elim⟩

namespace Unary

variable {B} {A : ZFSet.{u}} (U : B.Unary A)

/-- Image of the existing quotient predicate under this same collapse. -/
def predImage (a : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun q : {q : B.Model a // U.Pred a q} => B.collapse q.val

theorem mem_predImage (hs : Separates X s) (q : B.Model a) :
    B.collapse q ∈ U.predImage a ↔ U.Pred a q := by
  unfold predImage
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨p, e⟩ => B.collapse_injective hs e ▸ p.property, fun h => ⟨⟨q, h⟩, rfl⟩⟩

/-- A bound on A in the original structure bounds the entire image. -/
theorem predImage_subset (a : Ordinal.{u}) (β : P) (h : A ⊆ (B.param β).val) :
    U.predImage a ⊆ B.collapse (B.named a β) := by
  intro z hz
  obtain ⟨⟨q, hq⟩, rfl⟩ := ZFSet.mem_range.mp hz
  refine (B.mem_collapse _ _).mpr ⟨q, ?_, rfl⟩
  clear hz
  revert hq
  refine Quotient.inductionOn q ?_
  intro t
  let f : a.ToType → Index.{u} := place _ t.varFinsetLeft.countable_toSet
  have hf : StrictMonoOn f ↑t.varFinsetLeft := place_strict _ _
  rw [U.pred_mk t f hf, (B.read_named t f hf β).2]
  exact fun ht => h ht

end Unary
end IndiscernibleTerms.Bank

/-- Transitive set collapse with the fixed named ordinals and the transported
unary predicate, including its value at the bound itself. -/
theorem IUActualIndiscernibleTransitiveCollapse (hs : Separates X s) (a : Ordinal.{u})
    (β : P) (name : γ.ToType → P) (hβ : (B.param β).val = γ.toZFSet)
    (hn : ∀ i, (B.param (name i)).val = (i : Ordinal).toZFSet)
    {A : ZFSet.{u}} (U : B.Unary A) :
    (B.hull a).IsTransitive ∧
    (∃ e : B.Mem a ≃r (fun x y : B.hull a => x.val ∈ y.val), ∀ q, (e q).val = B.collapse q) ∧
    B.collapse (B.named a β) = γ.toZFSet ∧
    (∀ i, B.collapse (B.named a (name i)) = (i : Ordinal).toZFSet) ∧
    (∀ q : B.Model a, B.collapse q ∈ U.predImage a ↔ U.Pred a q) ∧
    (γ.toZFSet ∈ U.predImage a ↔ γ.toZFSet ∈ A) ∧
    (∀ z ∈ γ.toZFSet, z ∈ U.predImage a ↔ z ∈ A) ∧
    U.predImage a ∩ γ.toZFSet = A ∩ γ.toZFSet ∧
    (A ⊆ γ.toZFSet → U.predImage a = A) := by
  have top := B.collapse_named_le a name hn γ le_rfl β hβ
  have fixed (i : γ.ToType) :=
    B.collapse_named_le a name hn _ (Set.mem_Iio.mp i.toOrd.property).le _ (hn i)
  obtain ⟨-, -, -, -, read⟩ := IUActualIndiscernibleNamedBoundReadback B a β name hβ hn U
  have agree (z : ZFSet.{u}) (hz : z ∈ γ.toZFSet) : z ∈ U.predImage a ↔ z ∈ A := by
    rw [← top, B.mem_collapse] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨i, ⟨rfl, hi⟩, -⟩ := read q hq
    rw [U.mem_predImage hs, fixed]
    exact hi
  have restricted : U.predImage a ∩ γ.toZFSet = A ∩ γ.toZFSet := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_inter, ZFSet.mem_inter]
    exact ⟨fun ⟨h, hz⟩ => ⟨(agree z hz).mp h, hz⟩, fun ⟨h, hz⟩ => ⟨(agree z hz).mpr h, hz⟩⟩
  refine ⟨B.hull_transitive a, ⟨B.collapseIso hs a, B.collapseIso_val hs⟩,
    top, fixed, U.mem_predImage hs, ?_, agree, restricted, ?_⟩
  · rw [← top, U.mem_predImage hs, U.pred_named, hβ, top]
  · intro hA
    have sub : U.predImage a ⊆ γ.toZFSet := by
      rw [← top]
      exact U.predImage_subset a β (hβ.symm ▸ hA)
    rwa [ZFSet.inter_eq_left_of_subset sub, ZFSet.inter_eq_left_of_subset hA] at restricted

end
end IU.CardinalFoundation
