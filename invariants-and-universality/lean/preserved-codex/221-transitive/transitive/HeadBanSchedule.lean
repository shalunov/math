import HeadFiniteBans

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open Filter Topology

/-- An increasing clopen exhaustion with all membership tests coded
together in M. Its measure is evaluated on the full tape cylinders. -/
structure Exhaustion (Z : TransitiveZF M) where
  part : ℕ → Set Tape
  clopen : ∀ k, IsClopen (part k)
  mono : Monotone part
  code : D ((N Z).prod (Box.real Z)) (fun p => p.2.val ∈ part p.1)

namespace Exhaustion
variable (E : Exhaustion Z)

def domain : Set Tape := ⋃ k, E.part k

def Remove (d k l m : ℕ) :=
  ∀ x : R M, x.val ∈ E.part l → x.val ∉ E.part k → banned d m x.val

def Late (b n k : ℕ) :=
  n ≤ k ∧ ∀ l, ∃ m, E.Remove (exponent b (n+1)) k l m

theorem exists_late (b n : ℕ) : ∃ k, E.Late b n k := by
  let U := fun j => E.domain \ E.part j
  have u : IsOpen E.domain := isOpen_iUnion fun j => (E.clopen j).2
  have meas (j : ℕ) : NullMeasurableSet (U j) fairHaar :=
    (u.measurableSet.diff (E.clopen j).2.measurableSet).nullMeasurableSet
  have anti : Antitone U := fun _ _ le _ h => ⟨h.1,fun t => h.2 (E.mono le t)⟩
  have empty : (⋂ j, U j) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := mem_iInter.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h 0).1
    exact (h j).2 hj
  have tend := tendsto_measure_iInter_atTop meas anti ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at tend
  have pos : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)^(exponent b (n+1)))⁻¹ :=
    ENNReal.inv_pos.mpr (by finiteness)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop n).and (tend.eventually (gt_mem_nhds pos))).exists
  refine ⟨k,hk,fun l => ?_⟩
  have sub : E.part l \ E.part k ⊆ U k := fun _ h => ⟨mem_iUnion.mpr ⟨l,h.1⟩,h.2⟩
  obtain ⟨m,hm⟩ := clopen_bannable ((E.clopen l).inter (E.clopen k).compl)
    (exponent b (n+1)) ((measure_mono sub).trans hk'.le)
  exact ⟨m,fun x hl hx => hm x.val ⟨hl,hx⟩⟩

theorem code_remove {u v : α → ℕ} (hd : Num T x) (hk : Num T y) (hl : Num T u) (hm : Num T v) :
    D T (fun a => E.Remove (x a) (y a) (u a) (v a)) := by
  let B := Box.real Z
  have r := V.snd T B
  have a := E.code.comp (r:=fun p : α × R M => (u p.1,p.2)) ((hl.v.up B).pairing r)
  have b := E.code.comp (r:=fun p : α × R M => (y p.1,p.2)) ((hk.v.up B).pairing r)
  have g := codeBan (z:=Prod.snd) (hd.up B) (hm.up B) r
  exact D.each B (a.imp (b.not.imp g))

def cut (b n : ℕ) := least (E.Late b n)

theorem cut_spec (b n : ℕ) : E.Late b n (E.cut b n) := least_spec (E.exists_late b n)

theorem code_cut (b : ℕ) : Num (N Z) (E.cut b) := by
  let P := (N Z).prod (N Z)
  have i : Num (N Z) id := V.self _
  have k := Num.last (N Z)
  have n := i.up (N Z)
  have l := (Num.last P).up (N Z)
  have m := Num.last (P.prod (N Z))
  have cost := (Num.const b).add ((Num.const 3).mul n.succ.succ)
  have test := E.code_remove ((cost.up (N Z)).up (N Z)) ((k.up (N Z)).up (N Z)) l m
  exact codedLeast (p:=E.Late b) ((n.le k).and (D.each (N Z) (D.some (N Z) test)))

/-- The cutoffs themselves and the resulting sequence of bans are
both M-coded. No countable choice of arbitrary covers is assumed. -/
theorem schedule (b : ℕ) (cost : fairHaar E.domain ≤ ((2 : ℝ≥0∞)^(exponent b 0))⁻¹) :
    ∃ q : HistFn, seqCode q ∈ M ∧ ∀ x : R M, x.val ∈ E.domain →
      ∃ n, banned (exponent b n) (q n) x.val := by
  have sub : E.part (E.cut b 0) ⊆ E.domain := subset_iUnion _ _
  obtain ⟨a,ha⟩ := clopen_bannable (E.clopen _) _ ((measure_mono sub).trans cost)
  let batch := fun n => E.Remove (exponent b (n+1)) (E.cut b n) (E.cut b (n+1))
  let q : HistFn := Nat.rec (motive:=fun _ => ℕ) a (fun n _ => least (batch n))
  have i : Num (N Z) id := V.self _
  have k := E.code_cut b
  have l := k.comp (f:=Nat.succ) i.succ.v
  have d := (Num.const b).add ((Num.const 3).mul i.succ.succ)
  have m := Num.last (N Z)
  have test := E.code_remove (d.up (N Z)) (k.up (N Z)) (l.up (N Z)) m
  have least' := codedLeast (p:=batch) test
  have cq : Num (N Z) q :=
    Num.iter (s:=fun _ n _ => least (batch n)) i (Num.const a)
      (least'.comp (f:=fun p : (ℕ × ℕ) × ℕ => p.1.2) ((m.up (N Z)).v))
  refine ⟨q,(graph_iff (A:=naturals Z) (B:=naturals Z) q).mpr cq,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  have go (n : ℕ) (h : x.val ∈ E.part (E.cut b n)) :
      ∃ l, banned (exponent b l) (q l) x.val := by
    induction n with
    | zero => exact ⟨0,ha _ h⟩
    | succ n ih =>
      by_cases old : x.val ∈ E.part (E.cut b n)
      · exact ih old
      · have ex : ∃ m, batch n m := (E.cut_spec b n).2 _
        exact ⟨n+1,least_spec ex x h old⟩
  exact go j (E.mono (E.cut_spec b j).1 hj)

end Exhaustion
end InternalRHead
