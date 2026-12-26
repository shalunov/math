import HeadLayout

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

theorem layout_near (e : Numbering A) {r t : Samples A} {u v : Listing Z} {k : ℕ}
    (h : Near e k r t) (g : Near (numIndex Z) k u v) :
    Agree k (layout e t v) (layout e r u) := by
  intro j hj
  obtain ⟨a,b,rfl⟩ : ∃ a b, j = Nat.pair a b := ⟨_,_,(Nat.pair_unpair j).symm⟩
  have ha := (Nat.left_le_pair a b).trans_lt hj
  have hb := (Nat.right_le_pair a b).trans_lt hj
  by_cases m : ∃ i, e.num i = a
  · obtain ⟨i,rfl⟩ := m
    rw [layout_used,layout_used]
    exact h i ha b hb
  · rw [layout_gap _ _ _ _ _ m,layout_gap _ _ _ _ _ m]
    exact g a ha b hb

theorem layout_approx (e : Numbering A) (k : ℕ) (x : Tape) :
    ∃ t : Samples A, ∃ v : Listing Z, Agree k (layout e t v) x := by
  obtain ⟨a,ha⟩ := approxCentre e (fun i j => x (Nat.pair (e.num i) j)) k
  obtain ⟨b,hb⟩ := approxCentre (numIndex Z) (fun i j => x (Nat.pair i j)) k
  refine ⟨centre e a,centre (numIndex Z) b,fun j hj => ?_⟩
  obtain ⟨l,m,rfl⟩ : ∃ l m, j = Nat.pair l m := ⟨_,_,(Nat.pair_unpair j).symm⟩
  have hl := (Nat.left_le_pair l m).trans_lt hj
  have hm := (Nat.right_le_pair l m).trans_lt hj
  by_cases h : ∃ i, e.num i = l
  · obtain ⟨i,rfl⟩ := h
    rw [layout_used]
    exact (ha i hl m hm).symm
  · rw [layout_gap _ _ _ _ _ h]
    exact (hb l hl m hm).symm

/-- Closeness of layouts need not enforce closeness on the unused
part of the filler. Restore precisely that part using the original u. -/
theorem restore_gaps (e : Numbering A) (k : ℕ) (u v : Listing Z) :
    ∃ w : Listing Z, (∀ l, (∃ i, e.num i = l) → l < k → w l = u l) ∧
      ∀ l, (¬∃ i, e.num i = l) → w l = v l := by
  let F := (rows e k).image e.num
  refine ⟨splice F u v,?_,?_⟩
  · rintro l ⟨i,rfl⟩ hi
    have h : e.num i ∈ F := Finset.mem_image.mpr ⟨i,(mem_rows _ _ _).mpr hi,rfl⟩
    simp [splice,h]
  · intro l hl
    have h : l ∉ F := fun m => by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp m
      exact hl ⟨i,hi⟩
    simp [splice,h]

theorem dense_layout (e : Numbering A) (s : HistFn) (p n k : ℕ)
    (r : Samples A) (u : Listing Z) :
    ∃ t v, Near e k r t ∧ Near (numIndex Z) k u v ∧
      ∃ l, Need s n l (packed p e t v).val := by
  let z := layout e r u
  let d := max (width p) (Nat.pair k k)
  obtain ⟨l,hl,y,hy,hn⟩ := need_dense s n d (packed p e r u).val
  let b := fun j => if j < width p then z j else y j
  have same (j : ℕ) (hj : j < d) : b j = z j := by
    by_cases h : j < width p
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans ((hy _ hj).trans (ite_eq_right h))
  obtain ⟨t,v,hv⟩ := layout_approx e l b
  obtain ⟨w,hw,gw⟩ := restore_gaps e k u v
  have small (i j : ℕ) (hi : i < k) (hj : j < k) :
      layout e t v (Nat.pair i j) = layout e r u (Nat.pair i j) := by
    have m : Nat.pair i j < d := lt_max_of_lt_right
      ((Nat.pair_lt_pair_left j hi).trans (Nat.pair_lt_pair_right k hj))
    exact (hv _ (m.trans hl)).trans (same _ m)
  refine ⟨t,w,?_,?_,l,need_shift hn le_rfl ?_⟩
  · intro i hi j hj
    simpa only [layout_used] using small (e.num i) j hi hj
  · intro i hi j hj
    change i < k at hi
    change (w i).val j = (u i).val j
    by_cases h : ∃ a, e.num a = i
    · rw [hw i h hi]
    · rw [gw i h]
      change arr v i j = arr u i j
      simpa only [layout_gap e t v _ _ h,layout_gap e r u _ _ h] using small i j hi hj
  · intro i hi
    by_cases h : i < width p
    · have lt : i < d := lt_max_of_lt_left h
      exact (fits_packed p e t w i h).trans
        ((hy i lt).trans (fits_packed p e r u i h)).symm
    have restore : layout e t w i = layout e t v i := by
      obtain ⟨a,j,rfl⟩ : ∃ a j, i = Nat.pair a j := ⟨_,_,(Nat.pair_unpair i).symm⟩
      by_cases m : ∃ i, e.num i = a
      · obtain ⟨i,rfl⟩ := m
        rw [layout_used,layout_used]
      · rw [layout_gap _ _ _ _ _ m,layout_gap _ _ _ _ _ m]
        exact congrArg (fun z : R M => z.val j) (gw a m)
    change patchTape p (layout e t w) i = y i
    rw [patchTape,ite_eq_right h,restore,hv i hi]
    exact ite_eq_right h

theorem packed_sections (e : Numbering A) {s : HistFn} (hs : seqCode s ∈ M) (i : ℕ) :
    Typically e .category fun r => Typically (numIndex Z) .category fun u =>
      Regular s (packed i e r u).val := by
  let P := fun n r u => ∃ k, Need s n k (packed i e r u).val
  let G := arrayBox A
  let B := arrayBox (naturals Z)
  let H := (N Z).prod G
  have n : Num (H.prod B) (fun a => a.1.1) := (V.fst (N Z) G).up B
  have r := (V.snd (N Z) G).up B
  have u := V.snd H B
  have y := codePatched i e (r:=fun a : (ℕ × Samples A) × Listing Z => a.1.2)
    (u:=Prod.snd) r u
  have code := codeNeed hs (r:=fun a : ((ℕ × Samples A) × Listing Z) × ℕ =>
    (packed i e a.1.1.2 a.1.2).val) (n.up (N Z)) (Num.last _) (y.up (N Z))
  apply open_sections e (numIndex Z) P (D.some (N Z) code) _ (dense_layout e s i)
  rintro m a b ⟨k,hk⟩
  refine ⟨k,fun t v ht hv => ⟨k,need_shift hk le_rfl ?_⟩⟩
  intro j hj
  change patchTape i _ j = patchTape i _ j
  unfold patchTape
  rw [layout_near e ht hv j hj]

end InternalRHead
