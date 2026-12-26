import HeadTapeSplice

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

theorem test_language (Z : TransitiveZF M) (E : ℕ → Set Tape)
    (P : ℕ → ℕ → Tape → Prop)
    (hp : D (((N Z).prod (N Z)).prod (Box.real Z)) (fun t => P t.1.1 t.1.2 t.2.val))
    (spec : ∀ n x, x ∈ E n ↔ ∃ k, P n k x)
    (move : ∀ n k x y, P n k x → Agree k x y → P n k y) : openSequence M E := by
  apply code_by_prefix Z E (fun n k y => P n k y.val) hp
  · intro n x
    rw [spec]
    constructor
    · exact fun ⟨k,hk⟩ => ⟨k,fun y => move n k x y.val hk⟩
    · rintro ⟨k,t⟩
      obtain ⟨y,hy⟩ := inside_prefix Z x k
      exact ⟨k,move n k y.val x (t y hy) fun i hi => (hy i hi).symm⟩
  · exact fun n k y hy x hx => (spec _ _).mpr ⟨k,move n k y.val x hy fun i hi => (hx i hi).symm⟩

def levelNum (j m : ℕ) := j + m + 1 + m

theorem codeLevelNum (hj : Num T x) (hm : Num T y) :
    Num T (fun a => levelNum (x a) (y a)) := (hj.add hm).succ.add hm

def fibre (B : Basis) (F : Finset ℕ) (r : Tape) : Set Tape := blend F r ⁻¹' basicOpen B

theorem coded_fibres {B : ℕ → Basis} (hB : opensCode B ∈ M)
    (Z : TransitiveZF M) (F : Finset ℕ) (r : R M) (j : ℕ) :
    openSequence M (fun m => fibre (B (levelNum j m)) F r.val) := by
  apply test_language Z _ (fun m k t => partOpen (B (levelNum j m)) k (blend F r.val t))
  · let G := (N Z).prod (N Z)
    let H := Box.real Z
    have m : Num (G.prod H) (fun t => t.1.1) := (V.fst (N Z) (N Z)).up H
    have k := (Num.last (N Z)).up H
    have a := V.const (A:=G.prod H) r.property
    have t : V (G.prod H) (fun p => IU1082.real p.2.val) := V.snd G H
    exact codePart hB (blend_code F a t) (codeLevelNum (Num.const j) m) k
  · exact fun _ _ => part_all _ _
  · exact fun _ _ _ _ p h => part_move p (blend_agree _ (fun _ _ => rfl) h)

theorem part_small (B : Basis) (F : Finset ℕ) (r : Tape) (m : ℕ) :
    fairHaar (fibre B F r) ≤ (2⁻¹ : ℝ≥0∞)^m ↔
    ∀ k, fairHaar (pieceTest B F r k) ≤ (2⁻¹ : ℝ≥0∞)^m := by
  have eq : fibre B F r = ⋃ k, pieceTest B F r k := by
    ext t
    simp only [mem_iUnion]
    exact part_all B (blend F r t)
  have mono : Monotone (pieceTest B F r) := by
    rintro i j le t ⟨k,hk,h⟩
    exact ⟨k,hk.trans le,h⟩
  rw [eq,mono.measure_iUnion,iSup_le_iff]

theorem part_small_code {B : ℕ → Basis} (hB : opensCode B ∈ M)
    (F : Finset ℕ) {r : α → R M} {z : α → ℕ}
    (hr : V T (fun a => IU1082.real (r a).val))
    (hn : Num T x) (hm : Num T y) (hk : Num T z) :
    D T (fun a => fairHaar (pieceTest (B (x a)) F (r a).val (z a)) ≤ (2⁻¹ : ℝ≥0∞)^(y a)) := by
  let G := T.prod (N Z)
  let H := Box.real Z
  have t : V (G.prod H) (fun p => IU1082.real p.2.val) := V.snd G H
  have u := blend_code F ((hr.up (N Z)).up H) t
  have p := codePart hB u ((hn.up (N Z)).up H) ((hk.up (N Z)).up H)
  have q := codeBan (z:=Prod.snd) ((hm.up (N Z)).up H) ((Num.last T).up H) t
  apply (D.some (N Z) (D.each H (p.imp q))).congr
  intro a
  exact (small_clopen Z (piece_clopen (B (x a)) F (r a).val (z a)) (y a)).symm

def exceptional (B : ℕ → Basis) (F : Finset ℕ) (j : ℕ) : Set Tape :=
  {r | ∃ m, ¬ fairHaar (fibre (B (levelNum j m)) F r) ≤ (2⁻¹ : ℝ≥0∞)^m}

theorem exceptional_code {B : ℕ → Basis} (hB : opensCode B ∈ M)
    (Z : TransitiveZF M) (F : Finset ℕ) : openSequence M (exceptional B F) := by
  let P := fun j k r => ∃ m,
    ¬ fairHaar (pieceTest (B (levelNum j m)) F r k) ≤ (2⁻¹ : ℝ≥0∞)^m
  apply test_language Z _ P
  · let G := (N Z).prod (N Z)
    let H := Box.real Z
    let L := G.prod H
    have j : Num L (fun t => t.1.1) := (V.fst (N Z) (N Z)).up H
    have k := (Num.last (N Z)).up H
    have m := Num.last L
    have r := (V.snd G H).up (N Z)
    exact D.some (N Z) (part_small_code hB F (r:=fun t : ((ℕ × ℕ) × R M) × ℕ => t.1.2)
      r (codeLevelNum (j.up (N Z)) m) m (k.up (N Z))).not
  · intro j r
    simp only [exceptional,mem_ofPred_eq,P,part_small,not_forall]
    exact exists_comm
  · rintro j k x y ⟨m,hm⟩ h
    refine ⟨m,fun le => hm ((measure_mono ?_).trans le)⟩
    exact fun _ p => part_move p (blend_agree F h (fun _ _ => rfl))

end InternalRHead
