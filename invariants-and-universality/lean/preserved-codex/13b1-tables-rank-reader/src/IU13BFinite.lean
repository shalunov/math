import IU13BOrder

/-! Derive finite powers for the carrier from internal powers and
Separation. A finite subset is witnessed by a ground graph assigning
distinct positions below a von Neumann natural. -/
noncomputable section
namespace IU13B.Tables
open IUActualGroundForcing IU13B.First.Ground IU13B.Internal ZFSet
open scoped Classical

namespace Syntax
open IUActualGroundForcing.Membership
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "op" => IUActualGroundForcing.Membership.pack

def finiteSep : Formula :=
  (A fun X => A fun N => IUActualGroundForcing.Membership.separate X fun z =>
    Eb N fun n => exm fun f => Ab z fun x => Eb n fun i =>
      both (member (op i x) f) (Ab z fun y => implies (member (op i y) f) (equal x y))) 0

theorem finiteSep_closed : finiteSep.Scoped 0 := by decide
end Syntax

def Labelled (M z : Z) : Prop :=
  ∃ n ∈ omegaSet, ∃ f ∈ M, ∀ x ∈ z, ∃ i ∈ n, pair i x ∈ f ∧
    ∀ y ∈ z, pair i y ∈ f → x = y

theorem digit_mem (n : ℕ) (x : Z) : x ∈ digit n ↔ ∃ i < n, digit i = x := by
  induction n with
  | zero => simp [digit]
  | succ n ih =>
    have e : digit (n+1) = insert (digit n) (digit n) := by
      simp only [digit,Nat.cast_succ,Ordinal.toZFSet_add_one]
    rw [e,mem_insert_iff,ih]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨_,Nat.lt_succ_self _,rfl⟩
      · exact ⟨_,Nat.lt_succ_of_lt hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | l
      · exact Or.inl rfl
      · exact Or.inr ⟨_,l,rfl⟩

variable {M : Z} (P : InternalForcing M) (B : ModelsGround M) (U : SequenceFragment M)
include P B U

theorem range_in {α : Type 1} [Small.{0} α] [Finite α] (f : α → Z) (hf : ∀ x, f x ∈ M) :
    range f ∈ M := by
  let := Fintype.ofFinite α
  have base := (B.checkFragment P).toGroundBase
  have step (S : Finset α) : range (fun i : S => f i.val) ∈ M := by
    induction S using Finset.induction_on with
    | empty =>
      have eq : range (fun i : (∅ : Finset α) => f i.val) = digit 0 := by
        ext x
        simp [digit_mem]
      rw [eq]
      exact P.down U.omega_mem (mem_omegaSet 0)
    | @insert a S _ ih =>
      have eq : range (fun i : (insert a S : Finset α) => f i.val) =
          ({f a} : Z) ∪ range (fun i : S => f i.val) := by
        apply ZFSet.ext
        intro x
        rw [mem_union,mem_singleton,mem_range,mem_range]
        constructor
        · rintro ⟨⟨i,hi⟩,rfl⟩
          rcases Finset.mem_insert.mp hi with rfl | k
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨i,k⟩,rfl⟩
        · rintro (rfl|⟨i,rfl⟩)
          · exact ⟨⟨a,Finset.mem_insert_self _ _⟩,rfl⟩
          · exact ⟨⟨i.val,Finset.mem_insert_of_mem i.property⟩,rfl⟩
      rw [eq]
      exact base.union (base.singleton (hf a)) ih
  have eq : range f = range (fun i : (Finset.univ : Finset α) => f i.val) := by
    apply ZFSet.ext
    intro x
    rw [mem_range,mem_range]
    exact ⟨fun ⟨i,h⟩ => ⟨⟨i,Finset.mem_univ _⟩,h⟩,fun ⟨i,h⟩ => ⟨i.val,h⟩⟩
  rw [eq]
  exact step _

theorem subset_finite {z X : Z} (hX : X ∈ M) (sub : z ⊆ X) (hz : Finite ↥z) :
    z ∈ M ∧ Labelled M z := by
  let := Fintype.ofFinite ↥z
  let e := Fintype.equivFin ↥z
  let f := fun x : ↥z => pair (digit (e x).val) x.val
  have a (x : ↥z) : x.val ∈ M := P.down hX (sub x.property)
  have eq : range (fun x : ↥z => x.val) = z := by
    apply ZFSet.ext
    intro x
    rw [mem_range]
    exact ⟨fun ⟨y,h⟩ => h ▸ y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  have m := range_in P B U (fun x : ↥z => x.val) a
  rw [eq] at m
  have hf : range f ∈ M := range_in P B U f fun x =>
    (B.checkFragment P).pair (P.down U.omega_mem (mem_omegaSet _)) (a x)
  refine ⟨m,_,mem_omegaSet (Fintype.card ↥z),_,hf,fun x hx => ?_⟩
  let u : ↥z := ⟨x,hx⟩
  refine ⟨_,(digit_mem _ _).mpr ⟨_,(e u).isLt,rfl⟩,mem_range.mpr ⟨u,rfl⟩,?_⟩
  intro y _ h
  obtain ⟨v,k⟩ := mem_range.mp h
  obtain ⟨i,rfl⟩ := pair_inj.mp k
  exact congrArg Subtype.val (e.injective (Fin.ext (digit_inj i))).symm

omit P B U in
theorem labelled_finite {z : Z} (h : Labelled M z) : Finite ↥z := by
  obtain ⟨n,hn,f,_,h⟩ := h
  obtain ⟨m,rfl⟩ := mem_range.mp hn
  have chooseLabel (x : ↥z) : ∃ i : Fin m, pair (digit i.val) x.val ∈ f ∧
      ∀ y ∈ z, pair (digit i.val) y ∈ f → x.val = y := by
    obtain ⟨i,hi,k⟩ := h x.val x.property
    obtain ⟨j,hj,rfl⟩ := (digit_mem _ _).mp hi
    exact ⟨⟨j,hj⟩,k⟩
  choose l hl using chooseLabel
  apply Finite.of_injective l
  intro x y he
  apply Subtype.ext
  apply (hl x).2 y.val y.property
  rw [he]
  exact (hl y).1

theorem finite_powers (hs : Syntax.finiteSep.Realize M []) : FinitePowers M := by
  intro X hX
  obtain ⟨Y,hy,k⟩ := (B.base P).internal_power P hX
  have sep : DecisionFormula.Separate M Y (Labelled M) :=
    ((IUActualGroundForcing.Membership.realize_iff P (B.base P) _
      Syntax.finiteSep_closed).mp hs) _ hy _ U.omega_mem
  obtain ⟨F,hf,h⟩ := sep
  refine ⟨F,hf,fun z => ?_⟩
  constructor
  · intro hz
    have m := P.down hf hz
    obtain ⟨y,l⟩ := (h _ m).mp hz
    exact ⟨(k _ m).mp y,labelled_finite l⟩
  · rintro ⟨sub,fin⟩
    obtain ⟨m,l⟩ := subset_finite P B U hX sub fin
    exact (h _ m).mpr ⟨(k _ m).mpr sub,l⟩

end IU13B.Tables
