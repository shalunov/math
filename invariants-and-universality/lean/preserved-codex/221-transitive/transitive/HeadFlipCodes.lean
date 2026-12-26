import HeadSaturation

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
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
open ClassHitTests (rawXor)

def missAt (B : Basis) (m k : ℕ) (r : Tape) :=
  ∀ i < m, partOpen B k (rawXor (flips i) r)

theorem miss_move (B : Basis) (m k : ℕ) (r t : Tape)
    (h : missAt B m k r) (a : Agree k r t) : missAt B m k t := by
  intro i hi
  refine part_move (h i hi) ?_
  intro j hj
  unfold rawXor
  rw [a j hj]

theorem miss_clopen (B : Basis) (m k : ℕ) : IsClopen {r | missAt B m k r} := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    exact ⟨PiNat.cylinder y k,fun z hz t => hy (miss_move B m k z y t
      (PiNat.mem_cylinder_iff.mp hz)),PiNat.isOpen_cylinder _ _ _,
      PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩
  · apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    exact ⟨PiNat.cylinder y k,fun z hz =>
      miss_move B m k y z hy (fun i hi => (PiNat.mem_cylinder_iff.mp hz i hi).symm),
      PiNat.isOpen_cylinder _ _ _,PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩

theorem miss_all (B : Basis) (m : ℕ) (x : Tape) :
    x ∈ missed B m ↔ ∃ k, missAt B m k x := by
  constructor
  · intro h
    choose n hn using fun i : Fin m => (part_all B _).mp (h i.val i.isLt)
    obtain ⟨k,hk⟩ := (Set.finite_range n).bddAbove
    refine ⟨k,fun i hi => ?_⟩
    obtain ⟨l,hl,p⟩ := hn ⟨i,hi⟩
    exact ⟨l,hl.trans (hk (mem_range_self _)),p⟩
  · exact fun ⟨k,hk⟩ i hi => (part_all B _).mpr ⟨k,hk i hi⟩

theorem miss_code {B : Basis} (hB : opensCode (fun _ => B) ∈ M) {r : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (hm : Num T x) (hk : Num T y) :
    D T (fun a => missAt B (x a) (y a) (r a)) := by
  have i := Num.last T
  have v := codeFlip (hr.up (N Z)) i
  exact D.each (N Z) ((i.lt (hm.up _)).imp
    (codePart hB v (Num.const 0) (hk.up (N Z))))

theorem test_missed {B : Basis} (hB : opensCode (fun _ => B) ∈ M)
    (hn : Num T x) (hm : Num T y) :
    D T (fun a => fairHaar (missed B (y a)) ≤ (2⁻¹ : ℝ≥0∞)^(x a)) := by
  let G := T.prod (N Z)
  let H := G.prod (N Z)
  let C := Box.real Z
  have r : V (H.prod C) (fun p => IU1082.real p.2.val) := V.snd H C
  have k := ((Num.last T).up (N Z)).up C
  have i := (Num.last G).up C
  have m := ((hm.up (N Z)).up (N Z)).up C
  have n := ((hn.up (N Z)).up (N Z)).up C
  have d := miss_code hB r m k
  have b := codeBan (z:=Prod.snd) n i r
  apply (D.each (N Z) (D.some (N Z) (D.each C (d.imp b)))).congr
  intro a
  let U := fun j => {r | missAt B (y a) j r}
  have mono : Monotone U := by
    intro l q le z hz t ht
    obtain ⟨j,hj,v⟩ := hz t ht
    exact ⟨j,hj.trans le,v⟩
  have eq : missed B (y a) = ⋃ j, U j := by
    ext t
    rw [mem_iUnion]
    exact miss_all _ _ _
  rw [eq,mono.measure_iUnion,iSup_le_iff]
  exact forall_congr' fun j => (small_clopen Z (miss_clopen B (y a) j) (x a)).symm

theorem saturate {B : Basis} (hB : opensCode (fun _ => B) ∈ M)
    (Z : TransitiveZF M) (mass : fairHaar (basicOpen B)ᶜ ≠ 0) :
    ∃ E : ℕ → Set Tape, openSequence M E ∧
      (∀ n, fairHaar (E n) ≤ (2⁻¹ : ℝ≥0∞)^n) ∧
      ∀ r : R M, r.val ∉ ⋂ n, E n → ∃ i, (shifted Z i r).val ∉ basicOpen B := by
  let P := fun n m : ℕ => fairHaar (missed B m) ≤ (2⁻¹ : ℝ≥0∞)^n
  let cut := fun n => least (P n)
  have i : Num (N Z) id := V.self _
  have c : Num (N Z) cut :=
    codedLeast (p:=P) (test_missed hB (i.up (N Z)) (Num.last _))
  refine ⟨fun n => missed B (cut n),?_,fun n => least_spec (small_missed B mass n),?_⟩
  · apply test_language Z _ (fun n k => missAt B (cut n) k)
    · let H := (N Z).prod (N Z)
      let G := Box.real Z
      have r : V (H.prod G) (fun t => IU1082.real t.2.val) := V.snd H G
      exact miss_code hB r ((c.up (N Z)).up G) ((Num.last (N Z)).up G)
    · exact fun _ _ => miss_all _ _ _
    · exact fun _ => miss_move _ _
  · intro r hr
    by_contra! none
    exact hr (mem_iInter.mpr fun _ i _ => none i)

end InternalRHead
