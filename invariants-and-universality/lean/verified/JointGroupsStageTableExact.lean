module
public import JointGroupsFiniteCoverExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def toOrdinalSlots {X : Type u} {a : Cardinal.{u}} (h : Cardinal.mk X ≤ a) : X ↪ a.ord.ToType :=
  Classical.choice ((Cardinal.le_def _ _).mp (h.trans_eq (Cardinal.mk_ord_toType a).symm))

theorem tableFrom_receiving_labels {A B X : Type u} {a b : Cardinal.{u}}
    {fr : A ↪ a.ord.ToType} {fc : B ↪ a.ord.ToType} {F : A → B → X} {H : TableCode X b}
    (h : TableReceives (tableFrom fr fc F) H) :
    ∃ (r : A ↪ H.rows) (c : B ↪ H.cols), ∀ x y, H.val (r x) (c y) = F x y := by
  obtain ⟨r,c,h⟩ := h
  let e := Equiv.ofInjective fr fr.injective
  let f := Equiv.ofInjective fc fc.injective
  refine ⟨e.toEmbedding.trans r,f.toEmbedding.trans c,?_⟩
  intro x y
  have hh := h (e x) (f y)
  change H.val (r (e x)) (c (f y)) = F (e.symm (e x)) (f.symm (f y)) at hh
  change H.val (r (e x)) (c (f y)) = F x y
  simpa only [Equiv.symm_apply_apply] using hh

abbrev Bits := ℕ → ULift.{u} Bool

abbrev PackedLeft (I : ℕ → Type u) := Σ n : ℕ, I n × ℕ
abbrev PackedRight (I : ℕ → Type u) := Σ n : ℕ, I n

theorem packedRight_card {I : ℕ → Type u} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hI : ∀ n, Cardinal.mk (I n) ≤ a) : Cardinal.mk (PackedRight I) ≤ a := by
  let E : PackedRight I ↪ ℕ × a.ord.ToType :=
    ⟨fun p => (p.1,toOrdinalSlots (hI p.1) p.2),by
      rintro ⟨n,x⟩ ⟨m,y⟩ H
      have hnm : n = m := congrArg Prod.fst H
      subst m
      have hxy := (toOrdinalSlots (hI n)).injective (congrArg Prod.snd H)
      cases hxy
      rfl⟩
  apply (Cardinal.mk_le_of_injective E.injective).trans
  rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero,Cardinal.mk_ord_toType]
  exact (mul_le_mul' ha (le_refl a)).trans_eq (Cardinal.mul_eq_self ha)

theorem packedLeft_card {I : ℕ → Type u} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hI : ∀ n, Cardinal.mk (I n) ≤ a) : Cardinal.mk (PackedLeft I) ≤ a :=
  packedRight_card ha (fun n => by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
    exact (mul_le_mul' (hI n) ha).trans_eq (Cardinal.mul_eq_self ha))

def stageBitTable {I : ℕ → Type u} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hI : ∀ n, Cardinal.mk (I n) ≤ a) {D : Type u} (code : D → Bits)
    (v : ∀ n, I n → I n → D) : TableCode (ULift.{u} Bool) a :=
  tableFrom (toOrdinalSlots (packedLeft_card ha hI)) (toOrdinalSlots (packedRight_card ha hI))
    (fun r c => if h : r.1 = c.1 then code (v r.1 r.2.1 (h.symm ▸ c.2)) r.2.2 else ⟨false⟩)

abbrev TableLeft {b : Cardinal.{u}} (H : TableCode (ULift.{u} Bool) b) := (ℕ → H.rows) × ℕ
abbrev TableRight {b : Cardinal.{u}} (H : TableCode (ULift.{u} Bool) b) := H.cols × ℕ

def receiverPalette {D : Type u} {b : Cardinal.{u}} (H : TableCode (ULift.{u} Bool) b)
    (read : Bits → D) (r : TableLeft H) (c : TableRight H) : D :=
  read (fun k => H.val (r.1 k) c.1)

theorem stageBitTable_matching {I : ℕ → Type u} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hI : ∀ n, Cardinal.mk (I n) ≤ a) {D : Type u} (code : D → Bits) (read : Bits → D)
    (hcr : Function.LeftInverse read code) (ord : ∀ n, I n → ℕ) (v : ∀ n, I n → I n → D)
    (H : TableCode (ULift.{u} Bool) b) (h : TableReceives (stageBitTable ha hI code v) H) :
    ∃ (left : ∀ n, I n ↪ TableLeft H) (right : ∀ n, I n ↪ TableRight H),
      (∀ n x, (left n x).2 = ord n x) ∧ (∀ n y, (right n y).2 = ord n y) ∧
      ∀ n x y, receiverPalette H read (left n x) (right n y) = v n x y := by
  obtain ⟨r,c,hc⟩ := tableFrom_receiving_labels h
  let left (n : ℕ) : I n ↪ TableLeft H :=
    ⟨fun x => ((fun k => r ⟨n,x,k⟩),ord n x),fun x y hxy => by
      have hh := congrArg (fun z : TableLeft H => z.1 0) hxy
      have he := r.injective hh
      cases he
      rfl⟩
  let right (n : ℕ) : I n ↪ TableRight H :=
    ⟨fun y => (c ⟨n,y⟩,ord n y),fun x y hxy => by
      have hh := congrArg (fun z : TableRight H => z.1) hxy
      have he := c.injective hh
      cases he
      rfl⟩
  refine ⟨left,right,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro n x y
  change read (fun k => H.val (r ⟨n,x,k⟩) (c ⟨n,y⟩)) = v n x y
  have eq : (fun k => H.val (r ⟨n,x,k⟩) (c ⟨n,y⟩)) = code (v n x y) := by
    funext k
    simpa using hc ⟨n,x,k⟩ ⟨n,y⟩
  rw [eq,hcr]

#print axioms stageBitTable_matching
end
end IU.Root.Ch17.JointGroups
