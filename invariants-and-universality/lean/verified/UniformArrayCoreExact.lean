module
public import JointGroupsStageTableExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root IU.Root.Ch17.JointGroups
noncomputable section

abbrev Slot (b : Cardinal.{u}) := b.ord.ToType
abbrev Bitslot := ULift.{u} Bool
abbrev Array (r : ℕ) (b : Cardinal.{u}) (X : Type u) := (Fin r → Slot b) → X

def ArrayReceives {r : ℕ} {a b : Cardinal.{u}} {X : Type u} (A : Array r a X) (H : Array r b X) : Prop :=
  ∃ l : Fin r → Slot a → Slot b, ∀ x, H (fun i => l i (x i)) = A x

def ArrayCover (r : ℕ) (a b : Cardinal.{u}) (X : Type u) (q : Cardinal.{u}) : Prop :=
  CofinalAt (ArrayReceives (r:=r) (a:=a) (b:=b) (X:=X)) q

def ArrayNumber (r : ℕ) (a b : Cardinal.{u}) (X : Type u) : Cardinal.{u} :=
  sInf {q | ArrayCover r a b X q}

def zeroSlot {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) : Slot b :=
  Ordinal.ToType.mk ⟨0,show (0 : Ordinal.{u}) < b.ord from Cardinal.lt_ord.mpr (by
    rw [Ordinal.card_zero]
    exact Cardinal.aleph0_pos.trans_le hb)⟩

theorem array_cover_mono {r : ℕ} {a b q q' : Cardinal.{u}} {X : Type u} (h : q ≤ q') :
    ArrayCover r a b X q → ArrayCover r a b X q' := by
  rintro ⟨S,hS,hCov⟩
  exact ⟨S,hS.trans h,hCov⟩

theorem slot_nonempty {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) : Nonempty (Slot b) :=
  ⟨zeroSlot hb⟩

theorem slot_card_pair {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) {X Y : Type u}
    (hx : Cardinal.mk X ≤ b) (hy : Cardinal.mk Y ≤ b) : Cardinal.mk (X × Y) ≤ b := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' hx hy).trans_eq (Cardinal.mul_eq_self hb)

theorem slot_card_power {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (r : ℕ) :
    Cardinal.mk (Fin r → Slot b) ≤ b := by
  rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_ord_toType,Cardinal.mk_fin,Cardinal.lift_natCast]
  exact Cardinal.power_nat_le hb

theorem array_retract {r : ℕ} {a b : Cardinal.{u}} {X Y : Type u}
    (e : Y → X) (d : X → Y) (h : Function.LeftInverse d e) (q : Cardinal.{u}) :
    ArrayCover r a b X q → ArrayCover r a b Y q := by
  apply cofinalAt_of_coding (fun (A : Array r a Y) => e ∘ A) (fun (H : Array r b X) => d ∘ H) ?_ q
  rintro A H ⟨l,hl⟩
  exact ⟨l,fun x => (congrArg d (hl x)).trans (h (A x))⟩

theorem array_palette_embedding {r : ℕ} {a b : Cardinal.{u}} {X Y : Type u}
    [Nonempty X] (e : X ↪ Y) (q : Cardinal.{u}) :
    ArrayCover r a b Y q → ArrayCover r a b X q :=
  array_retract e (Function.invFun e) (Function.leftInverse_invFun e.injective) q

theorem array_bit_lower {r : ℕ} {a b : Cardinal.{u}} {X : Type u} (hX : (2 : Cardinal.{u}) ≤ Cardinal.mk X)
    (q : Cardinal.{u}) : ArrayCover r a b X q → ArrayCover r a b Bitslot.{u} q := by
  have hB : Cardinal.mk (Bitslot.{u}) ≤ Cardinal.mk X := by simpa using hX
  exact array_palette_embedding (Classical.choice ((Cardinal.le_def _ _).mp hB)) q

theorem arrayCover_has_some {r : ℕ} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) {X : Type u} [Nonempty X] :
    {q | ArrayCover r a b X q}.Nonempty := by
  classical
  let : Nonempty (Slot a) := slot_nonempty ha
  let e := toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab)
  let rd := Function.invFun e
  have hl := Function.leftInverse_invFun e.injective
  let F (A : Array r a X) : Array r b X := fun v => A (fun i => rd (v i))
  have hf (A : Array r a X) : ArrayReceives A (F A) :=
    ⟨fun _ => e,fun x => congrArg A (funext fun i => hl (x i))⟩
  exact ⟨Cardinal.mk (Array r b X),Set.univ,Cardinal.mk_univ.le,fun A => ⟨F A,Set.mem_univ _,hf A⟩⟩

theorem arrayCover_iff_number {r : ℕ} {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    {X : Type u} [Nonempty X] (q : Cardinal.{u}) :
    ArrayCover r a b X q ↔ ArrayNumber r a b X ≤ q := by
  let S := {q | ArrayCover r a b X q}
  have hi : sInf S ∈ S := csInf_mem (arrayCover_has_some ha hab)
  exact ⟨fun h => csInf_le (OrderBot.bddBelow S) h,fun h => array_cover_mono h hi⟩

theorem arrayNumber_eq_of_all_budgets {r s : ℕ} {a b : Cardinal.{u}} {X Y : Type u}
    (h : ∀ q, ArrayCover r a b X q ↔ ArrayCover s a b Y q) :
    ArrayNumber r a b X = ArrayNumber s a b Y :=
  congrArg sInf (Set.ext fun q => h q)

#print axioms arrayCover_iff_number
end
end IU.Root.Packing
