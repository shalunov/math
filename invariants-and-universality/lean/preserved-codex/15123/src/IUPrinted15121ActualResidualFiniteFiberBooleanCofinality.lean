import IUPrinted15122ActualStoneClopenRepresentationAndSeparation
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.SetTheory.Cardinal.Arithmetic

open Set
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v w
noncomputable section

/-- The actual product with its given index set, not a finite-power surrogate. -/
instance actualPointwisePowerAlgebra {σ : Signature.{v}} {I A : Type u} [AlgebraOf σ A] :
    AlgebraOf σ (I → A) where
  eval o a i := AlgebraOf.eval (σ := σ) o (fun j => a j i)

namespace ResidualFiber

private abbrev Code (X : Type u) := List (X ⊕ ULift.{u} (Option Bool))

private def step {X D : Type u} [BooleanAlgebra D] (levels : X → D)
    (stack : List D) (op : X ⊕ ULift.{u} (Option Bool)) : List D :=
  match op with
  | .inl i => levels i :: stack
  | .inr op => match op.down,stack with
    | none,_ => ⊥ :: stack
    | some false,x :: s => xᶜ :: s
    | some true,y :: x :: s => (x ⊔ y) :: s
    | _,_ => stack

private theorem represented (X D : Type u) [BooleanAlgebra D] (levels : X → D)
    {d : D} (hd : d ∈ BooleanSubalgebra.closure (Set.range levels)) :
    ∃ l : Code X, ∀ s : List D, l.foldl (step levels) s = d :: s := by
  refine BooleanSubalgebra.closure_bot_sup_induction (p := fun x _ =>
    ∃ l : Code X, ∀ s : List D, l.foldl (step levels) s = x :: s) ?_ ?_ ?_ ?_ hd
  · intro x hx
    obtain ⟨i,rfl⟩ := hx
    exact ⟨[.inl i],fun _ => rfl⟩
  · exact ⟨[.inr ⟨none⟩],fun _ => rfl⟩
  · rintro x _ y _ ⟨l,hl⟩ ⟨m,hm⟩
    refine ⟨l ++ m ++ [.inr ⟨some true⟩],fun s => ?_⟩
    simp only [List.foldl_append,hl,hm] <;> rfl
  · rintro x _ ⟨l,hl⟩
    refine ⟨l ++ [.inr ⟨some false⟩],fun s => ?_⟩
    rw [List.foldl_append,hl] <;> rfl

/-- A bound on the literal generated algebra, via finite lists of real
fiber names and three fixed Boolean instructions. -/
theorem closure_card_le_of_le {X D : Type u} [BooleanAlgebra D] (levels : X → D)
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hX : #X ≤ κ) :
    #(BooleanSubalgebra.closure (Set.range levels) : Type u) ≤ κ := by
  let out : Code X → D := fun l => (l.foldl (step levels) []).headD ⊥
  have hsub : (BooleanSubalgebra.closure (Set.range levels) : Set D) ⊆ Set.range out := by
    intro d hd
    obtain ⟨l,hl⟩ := represented X D levels hd
    refine ⟨l,?_⟩
    change (l.foldl (step levels) []).headD ⊥ = d
    rw [hl] <;> rfl
  have hOp : #(ULift.{u} (Option Bool)) ≤ κ :=
    (Cardinal.mk_lt_aleph0 (α := ULift.{u} (Option Bool))).le.trans hκ
  calc
    #(BooleanSubalgebra.closure (Set.range levels) : Type u) ≤ #(Set.range out) :=
      Cardinal.mk_subtype_le_of_subset hsub
    _ ≤ #(Code X) := Cardinal.mk_range_le
    _ ≤ max Cardinal.aleph0 #(X ⊕ ULift.{u} (Option Bool)) := Cardinal.mk_list_le_max _
    _ ≤ κ := by
      apply max_le hκ
      simp only [Cardinal.mk_sum,Cardinal.lift_id]
      exact Cardinal.add_le_of_le hκ hX hOp

variable {σ : Signature.{v}} {G A I : Type u} [AlgebraOf σ G] [AlgebraOf σ A]

def rawLevel (e : Hom σ G (I → A)) (x : G × A) : Set I :=
  {i | e.toFun x.1 i = x.2}

abbrev Base (e : Hom σ G (I → A)) :=
  BooleanSubalgebra.closure (Set.range (rawLevel e))

def level (e : Hom σ G (I → A)) (g : G) (a : A) : Base e :=
  ⟨rawLevel e (g,a),BooleanSubalgebra.mem_closure_of_mem ⟨(g,a),rfl⟩⟩

theorem base_nontrivial (e : Hom σ G (I → A)) (hI : Nonempty I) :
    Nontrivial (Base e) := by
  obtain ⟨i⟩ := hI
  refine ⟨⟨⊥,⊤,fun h => ?_⟩⟩
  have q := congrArg (fun b : Base e => (b : Set I)) h
  have hi : i ∈ ((⊤ : Base e) : Set I) := trivial
  rw [← q] at hi
  exact (show False from hi)

theorem base_card_le (e : Hom σ G (I → A)) [Finite A]
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hG : #G ≤ κ) :
    #(Base e : Type u) ≤ κ := by
  apply closure_card_le_of_le (rawLevel e) κ hκ
  simp only [Cardinal.mk_prod,Cardinal.lift_id]
  exact Cardinal.mul_le_of_le hκ hG ((Cardinal.mk_lt_aleph0 (α := A)).le.trans hκ)

def coordinatePoint (e : Hom σ G (I → A)) (i : I) : StonePoint (Base e) where
  mem b := i ∈ (b : Set I)
  top_mem := trivial
  bot_notMem := fun h => h
  inf_mem _ _ := Iff.rfl
  sup_mem _ _ := Iff.rfl
  compl_mem _ := Iff.rfl

private theorem pointMono {B : Type u} [BooleanAlgebra B] (p : StonePoint B)
    {a b : B} (hab : a ≤ b) (ha : p.mem a) : p.mem b := by
  have h : p.mem (a ⊓ b) := (inf_eq_left.mpr hab).symm ▸ ha
  exact ((p.inf_mem a b).mp h).2

private theorem memSup {B : Type u} [BooleanAlgebra B] (p : StonePoint B)
    {D : Type w} (f : D → B) (s : Finset D) :
    p.mem (s.sup f) ↔ ∃ a ∈ s, p.mem (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact ⟨fun h => (p.bot_notMem h).elim,fun ⟨a,ha,_⟩ => (Finset.notMem_empty a ha).elim⟩
  | insert a s ha ih =>
    rw [Finset.sup_insert,p.sup_mem,ih]
    constructor
    · rintro (h | ⟨b,hb,h⟩)
      · exact ⟨a,Finset.mem_insert_self a s,h⟩
      · exact ⟨b,Finset.mem_insert_of_mem hb,h⟩
    · rintro ⟨b,hb,h⟩
      rcases Finset.mem_insert.mp hb with hba | hbs
      · exact Or.inl (hba ▸ h)
      · exact Or.inr ⟨b,hbs,h⟩

private theorem memInf {B : Type u} [BooleanAlgebra B] (p : StonePoint B)
    {D : Type w} (f : D → B) (s : Finset D) :
    p.mem (s.inf f) ↔ ∀ a ∈ s, p.mem (f a) := by
  classical
  constructor
  · intro h a ha
    exact pointMono p (Finset.inf_le ha) h
  · intro h
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty]
      exact p.top_mem
    | insert a s ha ih =>
      rw [Finset.inf_insert,p.inf_mem]
      exact ⟨h a (Finset.mem_insert_self a s),ih (fun b hb => h b (Finset.mem_insert_of_mem hb))⟩

private theorem level_sup (e : Hom σ G (I → A)) [Fintype A] (g : G) :
    Finset.univ.sup (level e g) = ⊤ := by
  apply le_antisymm le_top
  change (Set.univ : Set I) ⊆ ((Finset.univ.sup (level e g) : Base e) : Set I)
  intro i _
  have hi : i ∈ (level e g (e.toFun g i) : Set I) := rfl
  exact (Finset.le_sup (f := level e g) (Finset.mem_univ (e.toFun g i))) hi

private theorem unique_level (e : Hom σ G (I → A)) [Fintype A]
    (g : G) (p : StonePoint (Base e)) : ∃! a : A, p.mem (level e g a) := by
  have htop : p.mem (Finset.univ.sup (level e g)) := (level_sup e g).symm ▸ p.top_mem
  obtain ⟨a,_,ha⟩ := (memSup p (level e g) Finset.univ).mp htop
  refine ⟨a,ha,fun b hb => ?_⟩
  by_contra hne
  have hd : level e g b ⊓ level e g a = ⊥ := by
    apply Subtype.ext
    ext i
    change (e.toFun g i = b ∧ e.toFun g i = a) ↔ False
    exact ⟨fun h => hne (h.1.symm.trans h.2),False.elim⟩
  exact p.never_two_disjoint hd ⟨hb,ha⟩

def read (e : Hom σ G (I → A)) [Fintype A] (g : G) (p : StonePoint (Base e)) : A :=
  Classical.choose (unique_level e g p)

theorem read_eq_iff_mem (e : Hom σ G (I → A)) [Fintype A]
    (g : G) (p : StonePoint (Base e)) (a : A) :
    read e g p = a ↔ p.mem (level e g a) := by
  have h : p.mem (level e g (read e g p)) ∧
      ∀ b, p.mem (level e g b) → b = read e g p := Classical.choose_spec (unique_level e g p)
  constructor
  · intro he
    exact he ▸ h.1
  · intro ha
    exact (h.2 a ha).symm

def intoBooleanPower (e : Hom σ G (I → A)) [Fintype A] :
    Hom σ G (BooleanPower (Base e) A) where
  toFun g :=
    ⟨read e g,(IsLocallyConstant.iff_exists_open (read e g)).2 fun p =>
      ⟨StonePoint.basic (level e g (read e g p)),StonePoint.basic_open _,
        (read_eq_iff_mem e g p _).mp rfl,fun q hq => (read_eq_iff_mem e g q _).mpr hq⟩⟩
  preserves o g := by
    apply LocallyConstant.ext
    intro p
    let a : Fin (σ.arity o) → A := fun j => read e (g j) p
    change read e (AlgebraOf.eval o g) p = AlgebraOf.eval o a
    apply (read_eq_iff_mem e _ p _).2
    have hi : p.mem (Finset.univ.inf (fun j => level e (g j) (a j))) :=
      (memInf p _ Finset.univ).2 (fun j _ => (read_eq_iff_mem e (g j) p _).mp rfl)
    refine pointMono p ?_ hi
    change (((Finset.univ.inf (fun j => level e (g j) (a j))) : Base e) : Set I) ⊆
      (level e (AlgebraOf.eval o g) (AlgebraOf.eval o a) : Set I)
    intro i h
    have hg : (fun j => e.toFun (g j) i) = a := by
      funext j
      exact (Finset.inf_le (f := fun j => level e (g j) (a j)) (Finset.mem_univ j)) h
    exact (congrFun (e.preserves o g) i).trans (congrArg (AlgebraOf.eval (σ := σ) (A := A) o) hg)

theorem intoBooleanPower_injective (e : Hom σ G (I → A)) [Fintype A]
    (he : Function.Injective e.toFun) : Function.Injective (intoBooleanPower e).toFun := by
  intro g h eq
  apply he
  funext i
  have hg : read e g (coordinatePoint e i) = e.toFun g i :=
    (read_eq_iff_mem e g _ _).2 rfl
  have hh : read e h (coordinatePoint e i) = e.toFun h i :=
    (read_eq_iff_mem e h _ _).2 rfl
  exact hg.symm.trans ((congrArg (fun f : BooleanPower (Base e) A => f (coordinatePoint e i)) eq).trans hh)

end ResidualFiber
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.ResidualFiber.base_card_le
#print axioms InvariantsUniversality.ResidualDetector.ResidualFiber.intoBooleanPower_injective
