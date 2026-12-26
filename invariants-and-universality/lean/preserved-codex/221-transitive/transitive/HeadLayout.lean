import HeadSpliceSections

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

/-- Fill unused row numbers with a second array. Every coordinate,
including a gap in the numbering, has exactly one source. -/
def layout (e : Numbering A) (r : Samples A) (u : Listing Z) (k : ℕ) : Bool :=
  decide ((∃ i, e.num i = k.unpair.1 ∧ arr r i k.unpair.2 = true) ∨
    (¬∃ i, e.num i = k.unpair.1) ∧ arr u k.unpair.1 k.unpair.2 = true)

theorem layout_used (e : Numbering A) (r : Samples A) (u : Listing Z) (i : I) (j : ℕ) :
    layout e r u (Nat.pair (e.num i) j) = arr r i j := by
  simp only [layout,Nat.unpair_pair,e.inj.eq_iff,exists_eq_left]
  simp

theorem layout_gap (e : Numbering A) (r : Samples A) (u : Listing Z) (l j : ℕ)
    (h : ¬∃ i, e.num i = l) :
    layout e r u (Nat.pair l j) = arr u l j := by
  have ne : ¬ ∃ i, e.num i = l ∧ arr r i j = true := fun ⟨i,hi,_⟩ => h ⟨i,hi⟩
  simp [layout,h,ne]

theorem codeLayout (e : Numbering A) {r : α → Samples A} {u : α → Listing Z}
    (hr : V T (fun a => (arrayBox A).c (r a)))
    (hu : V T (fun a => (arrayBox (naturals Z)).c (u a))) (hk : Num T x) :
    D T (fun a => layout e (r a) (u a) (x a) = true) := by
  have i := V.snd T A.toBox
  have row := (e.code.comp (f:=Prod.snd) i).eq (hk.left.up A.toBox)
  have t := evalM (A:=A) (B:=reals Z) (f:=fun p : α × I => r p.1) (x:=Prod.snd)
    (hr.up A.toBox) i
  have v := evalM (A:=naturals Z) (B:=reals Z) (f:=u) (x:=fun a => (x a).unpair.1)
    hu hk.left.v
  have b := ((hk.right.up A.toBox).v.mem t).congr
    (q:=fun p : α × I => arr (r p.1) p.2 (x p.1).unpair.2 = true) fun p => IU1082.mem_real (arr (r p.1) p.2) (x p.1).unpair.2
  have c := (hk.right.v.mem v).congr
    (q:=fun a => arr (u a) (x a).unpair.1 (x a).unpair.2 = true) fun p => IU1082.mem_real (arr (u p) (x p).unpair.1) (x p).unpair.2
  exact ((D.some A.toBox (row.and b)).or ((D.some A.toBox row).not.and c)).congr
    fun _ => decide_eq_true_iff.symm

def patchTape (i : ℕ) (x : Tape) (j : ℕ) := if j < width i then prefixOf i j else x j

theorem codePatched (i : ℕ) (e : Numbering A) {r : α → Samples A} {u : α → Listing Z}
    (hr : V T (fun a => (arrayBox A).c (r a)))
    (hu : V T (fun a => (arrayBox (naturals Z)).c (u a))) :
    V T (fun a => IU1082.real (patchTape i (layout e (r a) (u a)))) := by
  apply V.real
  have k := Num.last T
  have d := k.lt (Num.const (width i))
  have a := codePrefix (Num.const i) k
  have b := codeLayout e (r:=fun p : α × ℕ => r p.1) (u:=fun p => u p.1)
    (hr.up (N Z)) (hu.up (N Z)) k
  apply ((d.and a).or (d.not.and b)).congr
  intro p
  by_cases h : p.2 < width i <;> simp [patchTape,h]

def packed (i : ℕ) (e : Numbering A) (r : Samples A) (u : Listing Z) : R M :=
  ⟨patchTape i (layout e r u),
    (codePatched i e (T:=N Z) (r:=fun _ => r) (u:=fun _ => u)
      (V.const ((arrayBox A).mem r)) (V.const ((arrayBox (naturals Z)).mem u))).memM 0⟩

theorem fits_packed (i : ℕ) (e : Numbering A) (r : Samples A) (u : Listing Z) :
    Fits i (packed i e r u).val := by
  intro j hj
  exact ite_eq_left hj

theorem packed_draw (i : ℕ) (e : Numbering A) (a r : Samples A) (u : Listing Z) :
    draw a (splitReal e (packed i e r u)) = draw a r := by
  apply finite_changes
  intro j
  rw [split_spec]
  refine (finite_Iio (width i)).subset ?_
  intro k ne
  change k < width i
  by_contra! ge
  have le := ge.trans (Nat.right_le_pair (e.num j) k)
  apply ne
  change patchTape i (layout e r u) (Nat.pair (e.num j) k) = _
  rw [patchTape,ite_eq_right (not_lt.mpr le),layout_used]

theorem packed_tied (e : Numbering A) (r t : Samples A) (u : Listing Z) (n : ℕ)
    {i j : ℕ} (eq : width i = width j) :
    Tied n (width i) (packed i e r u).val (packed j e (splice (rows e n) r t) u).val := by
  intro k hk lt
  change patchTape i _ k = patchTape j _ k
  rw [patchTape,patchTape,← eq,ite_eq_right (not_lt.mpr hk),ite_eq_right (not_lt.mpr hk)]
  generalize h : k.unpair = p at lt
  obtain ⟨l,m⟩ := p
  have he : k = Nat.pair l m := by simpa only [h] using (Nat.pair_unpair k).symm
  rw [he]
  by_cases used : ∃ a, e.num a = l
  · obtain ⟨a,rfl⟩ := used
    rw [layout_used,layout_used]
    have ha := (mem_rows e n a).mpr lt
    simp [arr,splice,ha]
  · rw [layout_gap _ _ _ _ _ used,layout_gap _ _ _ _ _ used]

end InternalRHead
