import DropRun
import Mathlib.Topology.Baire.Lemmas

open Set Filter Topology Function InvariantsUniversality.GregoryFragment
open scoped Classical
namespace IU355
open Key

namespace Run
variable {U : ℕ → Set X} {B : ActualThreeColumnBank U} (r : Run B)

theorem distinct (x : X) : Injective (r.output x) := by
  intro i j e
  let m := max i j + 1
  have a : i < (r.p m x).length := (Nat.lt_succ_of_le (le_max_left i j)).trans_le (r.long m x)
  have b : j < (r.p m x).length := (Nat.lt_succ_of_le (le_max_right i j)).trans_le (r.long m x)
  rw [r.reads x m _ a, r.reads x m _ b] at e
  have g := (r.ready m x).toGood
  have z : (⟨i,a⟩ : Fin (r.p m x).length) = ⟨j,b⟩ := g.nd.injective_get
    (g.inj (List.getElem_mem a) (List.getElem_mem b) (B.independent e))
  exact congrArg Fin.val z

theorem exact_range (x : X) : range (r.output x) = range (val B x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨a,rfl⟩
  cases a with
  | dot i => exact r.appears ((r.ready (i+1) x).covered i (Nat.lt_succ_self i))
  | mark i b =>
    apply r.appears ((r.step i x).pair.mem (List.mem_append_right _ ?_))
    cases e : bit x i <;> cases b <;> simp [marks,e]
  | row i k =>
    have ex : ∃ j, x j = x i := ⟨i,rfl⟩
    let j := Nat.find ex
    have f : Fresh x j := fun l e => Nat.find_min ex l.isLt (e.symm.trans (Nat.find_spec ex))
    obtain ⟨d,t⟩ := fresh_test f
    let n := Nat.pair (Nat.pair j k) d
    have h := (r.step n x).issued (by simpa [due,req,n] using t)
    have u : row j k ∈ r.p (n+1) x := by simpa [task,req,n] using h
    have e : x j = x i := Nat.find_spec ex
    simpa only [val,payload,e] using r.appears u

theorem sub (x y : X) : range (r.output x) ⊆ range (r.output y) ↔ range x ⊆ range y := by
  rw [r.exact_range,r.exact_range]
  constructor
  · intro h
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,e⟩ := h (mem_range_self (f := val B x) (row i 0))
    have t : payload y a = payload x (row i 0) := B.independent e
    cases a with
    | row j k => exact ⟨j,(tag_eq (Prod.mk.inj t).2).2⟩
    | _ => exact absurd (tag_eq (Prod.mk.inj t).2).1 (by decide)
  · intro h
    rintro _ ⟨a,rfl⟩
    cases a with
    | row i k =>
      obtain ⟨j,e⟩ := h (mem_range_self (f := x) i)
      exact ⟨row j k,by simp only [val,payload,e]⟩
    | dot i => exact ⟨dot i,rfl⟩
    | mark i b => exact ⟨mark i b,rfl⟩

end Run

theorem comeager_copy {G : Set X} (h : G ∈ residual X) :
    ∃ f : X → X, Continuous f ∧ Injective f ∧ (∀ x, f x ∈ G) ∧
      (∀ x, Injective (f x)) ∧ (∀ x y, range (f x) = range (f y) ↔ range x = range y) := by
  obtain ⟨D,sub,g,d⟩ := mem_residual.mp h
  obtain ⟨U,o,rfl⟩ := isGδ_iff_eq_iInter_nat.mp g
  obtain ⟨B⟩ := actual_threeColumn_bank_exists U (fun j => ⟨o j,d.mono (iInter_subset U j)⟩)
  obtain ⟨r⟩ := run_exists B o
  refine ⟨r.output,r.cont,r.inj,fun x => sub (mem_iInter.mpr fun n =>
    r.hit n x _ (r.reads x (n+1))),r.distinct,fun x y => ?_⟩
  exact ⟨fun e => Set.Subset.antisymm ((r.sub x y).mp e.le) ((r.sub y x).mp e.ge),
    fun e => Set.Subset.antisymm ((r.sub x y).mpr e.le) ((r.sub y x).mpr e.ge)⟩

end IU355
#print axioms IU355.Run.exact_range
#print axioms IU355.comeager_copy
