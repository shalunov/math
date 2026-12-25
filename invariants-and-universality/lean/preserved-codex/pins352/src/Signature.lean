import Virtual

open Set Filter Function EastonGround Order
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryCollapse
open scoped Classical
namespace Pins
noncomputable section
universe u x
namespace Signature

variable {P Q : Type u} [Preorder P] [Preorder Q]

abbrev Tape (P : Type u) [Preorder P] := ℕ → ℕ → PosetRO P

def test (c : EnumerationTest) (V : Tape P) (W : Tape Q) : PosetRO (P × Q) :=
  enumerationBooleanValue (pairedName (actualPosetROIndependentProduct P Q) V W) c

theorem atom_left (V : Tape P) (W : Tape Q) (i k : ℕ) (b : Bool) (h : i % 2 = 0) :
    test (.atom i k b) V W = roFst (enumerationBooleanValue V (.atom (i/2) k b)) := by
  cases b <;> simp only [test,enumerationBooleanValue,pairedName,ite_eq_left h,
    Bool.false_eq_true,ite_false,ite_true,←map_compl'] <;> rfl

theorem atom_right (V : Tape P) (W : Tape Q) (i k : ℕ) (b : Bool) (h : i % 2 ≠ 0) :
    test (.atom i k b) V W = roSnd (enumerationBooleanValue W (.atom (i/2) k b)) := by
  cases b <;> simp only [test,enumerationBooleanValue,pairedName,ite_eq_right h,
    Bool.false_eq_true,ite_false,ite_true,←map_compl'] <;> rfl

theorem neg_iff (c : EnumerationTest) (V : Tape P) (W : Tape Q) (p : P) (q : Q) :
    (p,q) ∈ roSet (test (.neg c) V W) ↔
      ∀ z ≤ (p,q), z ∉ roSet (test c V W) := by
  unfold test
  rw [enumerationBooleanValue]
  exact lower_mem_hnot _ _

theorem conj_iff (c : ℕ → EnumerationTest) (V : Tape P) (W : Tape Q) (p : P) (q : Q) :
    (p,q) ∈ roSet (test (.conjunction c) V W) ↔
      ∀ n, (p,q) ∈ roSet (test (c n) V W) := by
  unfold test
  rw [enumerationBooleanValue]
  exact roSet_iInf_arb _ _

/-- A set of possible right-hand signatures suffices for each fixed Borel
test, uniformly over all possible names and preorders in this universe. -/
theorem exists_signature (c : EnumerationTest) :
    ∃ (A : Type u) (sig : ∀ (Q : Type u) [Preorder Q], Tape Q → Q → A),
    ∀ (P Q R : Type u) [Preorder P] [Preorder Q] [Preorder R]
      (V : Tape P) (W : Tape Q) (T : Tape R) (p : P) (q : Q) (r : R),
    sig Q W q = sig R T r →
    ((p,q) ∈ roSet (test c V W) ↔ (p,r) ∈ roSet (test c V T)) := by
  induction c with
  | atom i k b =>
    refine ⟨ULift.{u} Prop,fun Q _ W q =>
      ⟨q ∈ roSet (enumerationBooleanValue W (.atom (i/2) k b))⟩,?_⟩
    intro P Q R _ _ _ V W T p q r e
    by_cases h : i % 2 = 0
    · rw [atom_left V W i k b h,atom_left V T i k b h,roFst_read,roFst_read]
    · rw [atom_right V W i k b h,atom_right V T i k b h,roSnd_read,roSnd_read]
      exact Iff.of_eq (congrArg ULift.down e)
  | neg c ih =>
    obtain ⟨A,sig,hs⟩ := ih
    refine ⟨Set A,fun Q _ W q => sig Q W '' Iic q,?_⟩
    intro P Q R _ _ _ V W T p q r e
    dsimp only at e
    rw [neg_iff,neg_iff]
    constructor
    · rintro h ⟨x,z⟩ hxz hm
      have hit : sig R T z ∈ sig Q W '' Iic q := by rw [e]; exact mem_image_of_mem _ hxz.2
      obtain ⟨y,hy,he⟩ := hit
      exact h (x,y) ⟨hxz.1,hy⟩ ((hs P Q R V W T x y z he).mpr hm)
    · rintro h ⟨x,y⟩ hxy hm
      have hit : sig Q W y ∈ sig R T '' Iic r := by rw [←e]; exact mem_image_of_mem _ hxy.2
      obtain ⟨z,hz,he⟩ := hit
      exact h (x,z) ⟨hxy.1,hz⟩ ((hs P Q R V W T x y z he.symm).mp hm)
  | conjunction cs ih =>
    choose A sig hs using ih
    refine ⟨(n : ℕ) → A n,fun Q _ W q n => sig n Q W q,?_⟩
    intro P Q R _ _ _ V W T p q r e
    rw [conj_iff,conj_iff]
    exact forall_congr' fun n => hs n P Q R V W T p q r (congrFun e n)


end Signature

/-- Assign each stable presentation the set of its condition signatures
for the Borel relation. Equal signature sets imply equivalence, using
stability of one presentation and the original product test. -/
theorem small_signature {X : Type x} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    ∃ (A : Type u) (code : Virtual.{u,x} F → A), ∀ a b,
      code a = code b → Eqv F a.t b.t := by
  rcases isEmpty_or_nonempty X with empty | ne
  · refine ⟨ULift.{u} Unit,fun _ => ⟨()⟩,fun a _ _ => ?_⟩
    exact (empty.false (a.t ⟨fun _ => Classical.choice a.ne,fun _ _ _ => le_rfl⟩)).elim
  let C := HostBorelCoding.make X
  have borel : MeasurableSet {z | F.r (C.back (evenRead z)) (C.back (oddRead z))} :=
    mF.preimage ((C.backBorel.comp measurable_evenRead).prodMk
      (C.backBorel.comp measurable_oddRead))
  obtain ⟨c,ec⟩ := EnumerationTest.exists_code_of_borel borel
  obtain ⟨A,sig,hs⟩ := Signature.exists_signature.{u} c
  choose V _ ev using fun a : Virtual.{u,x} F => a.name.coding C
  refine ⟨Set A,fun a => range (sig a.P (V a)),?_⟩
  intro a b e
  have st : HostTest C F (V a) (V a) := (hostTest_iff C F mF (ev a) (ev a)).mpr a.stable
  obtain ⟨d,ed,hd⟩ := st
  have hc : Signature.test c (V a) (V a) = ⊤ := by
    unfold Signature.test
    rw [enumerationBoolean_ext _ c d (Set.ext_iff.mp (ec.symm.trans ed))]
    exact hd
  apply (hostTest_iff C F mF (ev a) (ev b)).mp
  refine ⟨c,ec,eq_top_of_all_roSet _ ?_⟩
  rintro ⟨p,r⟩
  dsimp only at e
  have hit : sig b.P (V b) r ∈ range (sig a.P (V a)) := by rw [e]; exact mem_range_self _
  obtain ⟨q,hq⟩ := hit
  apply (hs a.P a.P b.P (V a) (V a) (V b) p q r hq).mp
  rw [hc]
  exact roSet_top _

end
end Pins
#print axioms Pins.Signature.exists_signature
#print axioms Pins.small_signature
