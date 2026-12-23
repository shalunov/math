module
public import JointGroupsSortedProfileHistoryExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def infiniteProfileWindows (P : SortedOperationSignature.{u}) : ProfileWindows P :=
  ⟨fun _ _ => True,fun _ => trivial,fun _ _ _ _ => trivial⟩

theorem infinite_profileSchedule_bound (P : SortedOperationSignature.{u}) [Countable P.Sym]
    {q : Cardinal.{u}} (hq : 1 ≤ q) :
    Cardinal.mk (ProfileSchedule (infiniteProfileWindows P) q) ≤ q ^ ℵ₀ := by
  rw [ProfileSchedule,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact Cardinal.power_le_power_left (ne_of_gt (zero_lt_one.trans_le hq)) Cardinal.mk_le_aleph0

def SortArrowReverse (P : SortedOperationSignature.{u}) (t s : P.sorts) : Prop :=
  ∃ (f : P.Sym) (i : Fin (P.arity f)), P.output f = t ∧ P.input f i = s

def SortedAcyclic (P : SortedOperationSignature.{u}) : Prop :=
  ∀ s, ¬ Relation.TransGen (SortArrowReverse P) s s

section FiniteHeight
variable (P : SortedOperationSignature.{u}) [Fintype P.sorts] (hA : SortedAcyclic P)

include hA in
theorem sortArrow_wf : WellFounded (Relation.TransGen (SortArrowReverse P)) := by
  let : IsTrans P.sorts (Relation.TransGen (SortArrowReverse P)) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  let : Std.Irrefl (Relation.TransGen (SortArrowReverse P)) := ⟨hA⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

def outgoingSorts (s : P.sorts) : Finset P.sorts :=
  Finset.univ.filter (fun t => SortArrowReverse P t s)

theorem outgoingSorts_mem {s t : P.sorts} (h : SortArrowReverse P t s) : t ∈ outgoingSorts P s :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

def outgoingSortHeight (s : P.sorts) : ℕ :=
  (sortArrow_wf P hA).fix (fun s (rec : ∀ t, Relation.TransGen (SortArrowReverse P) t s → ℕ) =>
    (outgoingSorts P s).attach.sup (fun t =>
      rec t.val (Relation.TransGen.single (Finset.mem_filter.mp t.property).2) + 1)) s

theorem outgoingSortHeight_decreases {s t : P.sorts} (h : SortArrowReverse P t s) :
    outgoingSortHeight P hA t < outgoingSortHeight P hA s := by
  unfold outgoingSortHeight
  rw [WellFounded.fix_eq (x:=s)]
  exact Finset.le_sup (f:=fun z : (outgoingSorts P s) =>
    (sortArrow_wf P hA).fix (fun s (rec : ∀ t, Relation.TransGen (SortArrowReverse P) t s → ℕ) =>
      (outgoingSorts P s).attach.sup (fun t =>
        rec t.val (Relation.TransGen.single (Finset.mem_filter.mp t.property).2) + 1)) z.val + 1)
    (Finset.mem_attach _ ⟨t,outgoingSorts_mem P h⟩)

def finiteProfileWindows : ProfileWindows P where
  allowed s n := n ≤ outgoingSortHeight P hA s
  start _s := Nat.zero_le _
  next f _ h i := (Nat.succ_le_succ h).trans (outgoingSortHeight_decreases P hA ⟨f,i,rfl,rfl⟩)

theorem finite_profileJobs [Finite P.Sym] : Finite (ProfileJobs (finiteProfileWindows P hA)) := by
  let hFin (f : P.Sym) : Finite (ProfileTime (finiteProfileWindows P hA) (P.output f)) :=
    Finite.of_injective (fun n => (⟨n.val,Nat.lt_succ_of_le n.property⟩ :
      Fin (outgoingSortHeight P hA (P.output f)+1))) (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  exact inferInstance

theorem finite_profileSchedule_bound [Finite P.Sym] {q : Cardinal.{u}}
    (hq : q = 1 ∨ ℵ₀ ≤ q) :
    Cardinal.mk (ProfileSchedule (finiteProfileWindows P hA) q) ≤ q := by
  let : Finite (ProfileJobs (finiteProfileWindows P hA)) := finite_profileJobs P hA
  let : Fintype (ProfileJobs (finiteProfileWindows P hA)) := Fintype.ofFinite _
  rw [ProfileSchedule,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType,
    Cardinal.mk_fintype,Cardinal.power_natCast]
  obtain rfl | hq := hq
  · rw [one_pow]
  · exact Cardinal.power_nat_le hq
end FiniteHeight

#print axioms infinite_profileSchedule_bound
#print axioms finite_profileSchedule_bound
end
end IU.Root.Ch17.JointGroups
