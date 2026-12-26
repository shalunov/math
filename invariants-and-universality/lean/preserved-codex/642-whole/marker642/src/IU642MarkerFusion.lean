import IU642MarkerRefine

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

variable {F : Real M → Real M}

def nextChart (F : Real M → Real M) (n s : N M) := least (Refines F n s)
def charts (F : Real M → Real M) := iter 0 (nextChart F)
def stops (F : Real M → Real M) (n : N M) := lo (charts F n)
def piece (F : Real M → Real M) (x : Real M) (n : N M) :=
  initial (displayAt F n (charts F n) x) (stops F n)
def compressed (F : Real M → Real M) (w : N M) := piece F (padded w) (lo w)

theorem chartStep (df : MapCode F) : Step (nextChart F) := by
  intro Γ A i j a b
  apply Num.pick (r:=fun z => First (Refines F (i z) (j z)))
  have m := Num.norm (V.last A)
  have n := Num.norm (V.last A.up)
  exact (drefines df a.up b.up m).and
    (D.allN (r:=fun (z : Γ × M.obj) k => k < asN M z.2 → ¬ Refines F (i z.1) (j z.1) k)
      ((n.lt m.up).imp (drefines df a.up.up b.up.up n).neg))

theorem chartsIn (df : MapCode F) : Inside (charts F) :=
  graph_exists (Num.iter (s:=fun _ => nextChart F) (Num.const _) (Num.norm (V.root M))
    (chartStep df (Num.norm (V.last _).up) (Num.norm (V.last _))))

theorem charts0 (df : MapCode F) : charts F 0 = 0 := iter_zero _ (chartStep df)

theorem advances (df : MapCode F) (cf : Continuous F) (hf : ∀ x y, Harm x y ↔ Harm (F x) (F y)) :
    ∀ n, Refines F n (charts F n) (charts F (S n)) := by
  have step (n) (g : Ready F n (charts F n)) : Refines F n (charts F n) (charts F (S n)) := by
    rw [show charts F (S n) = nextChart F n (charts F n) from iter_succ _ (chartStep df) n]
    exact (least_spec (P:=Refines F n (charts F n))
      (drefines df (Num.const _) (Num.const _) (Num.norm (V.root _)))
      (refines_exists df cf hf g)).1
  intro n
  apply step
  apply D.ind (r:=fun i => Ready F i (charts F i)) _ _ _ n
  · have a := Num.norm (V.root M)
    exact ready_def df a ((FnV.fixed (chartsIn df)).call a)
  · rw [charts0 df]; exact ready_zero _
  exact fun i h => (step i h).2.1

theorem dpiece {x : Γ → Real M} (df : MapCode F) (a : RV A x) (b : Num A i) :
    Num A (fun z => piece F (x z) (i z)) := by
  have c := (FnV.fixed (chartsIn df)).call b
  exact dinit (ddisplay df b c a) c.lo

theorem compressedIn (df : MapCode F) : Inside (compressed F) :=
  graph_exists (dpiece df (dpadded (Num.norm (V.root _))) (Num.norm (V.root _)).lo)

theorem compressed_eval (F : Real M → Real M) (x : Real M) (n : N M) :
    compressed F (initial x n) = piece F x n := by
  have a : lo (initial x n) = n := lo_tab _ _
  rw [compressed,a]
  unfold piece displayAt
  rw [chart_dep _ _ _ (sample x n).flip]

theorem pieceChain (df : MapCode F) (cf : Continuous F) (hf : ∀ x y, Harm x y ↔ Harm (F x) (F y))
    (x : Real M) : Chain (piece F x) := by
  have u := advances df cf hf
  have grow (n) : lo (piece F x n) < lo (piece F x (S n)) := by
    rw [piece,piece,initial,initial,lo_tab,lo_tab]
    exact (u n).1
  refine ⟨graph_exists (dpiece df (RV.const _) (Num.norm (V.root _))),grow,
    fun i => ⟨le_of_lt (grow i),?_⟩⟩
  intro j h
  have k := trans h (grow i)
  simp only [piece,initial,lo_tab] at h k ⊢
  rw [look_tab (bitIn _) h,look_tab (bitIn _) k]
  exact (u i).2.2.1 x j h

theorem compressedTree (df : MapCode F) (cf : Continuous F)
    (hf : ∀ x y, Harm x y ↔ Harm (F x) (F y)) : Tree (stops F) (compressed F) := by
  refine ⟨graph_exists (((FnV.fixed (chartsIn df)).call (Num.norm (V.root M))).lo),
    compressedIn df,?_,fun n => (advances df cf hf n).1,?_⟩
  · rw [stops,charts0 df,lo_zero]
  intro x n
  rw [compressed_eval]
  refine ⟨lo_tab _ _,fun i hi => ?_⟩
  rw [table_bit (compressedIn df),compressed_eval]
  exact congrArg bool ((pieceChain df cf hf x).readout hi)

theorem pieceAgree (h : Tree (stops F) (compressed F)) (x : Real M) (n : N M) :
    Agree (tableMap (compressed F) x) (displayAt F n (charts F n) x) (stops F n) := by
  have f := (h.2.2.2.2 x n).2
  rw [compressed_eval] at f
  have p := f.compare (initialFits _ _)
  rwa [piece,initial,lo_tab] at p

theorem compressedAccuracy (df : MapCode F) (cf : Continuous F)
    (hf : ∀ x y, Harm x y ↔ Harm (F x) (F y)) (n : N M) (x y : Real M) :
    Accuracy (stops F) n x y (tableMap (compressed F) x) (tableMap (compressed F) y) := by
  have h := compressedTree df cf hf
  unfold Accuracy
  dsimp only
  rw [band_same (pieceAgree h x (S n)) (pieceAgree h y (S n))]
  exact (advances df cf hf n).2.2.2 x y

/-- The same compact range. There is no restriction to standard heights.
Only first-order separation, replacement and internally least codes are needed. -/
theorem internal_block_copy (df : MapCode F) (cf : Continuous F)
    (hf : ∀ x y, Harm x y ↔ Harm (F x) (F y)) :
    ∃ m t, Tree m t ∧ Reduces t ∧
      (∀ x, ∃ y, F y = tableMap t x) ∧
      ∀ n x y, Accuracy m n x y (tableMap t x) (tableMap t y) := by
  have h := compressedTree df cf hf
  have d := compressedAccuracy df cf hf
  refine ⟨stops F,compressed F,h,accurate_reduction h d,?_,d⟩
  intro x
  apply range_closed df cf
  intro n
  exact ⟨_,(pieceAgree h x n).short (h.inc n)⟩
end IU823FO.CM642
