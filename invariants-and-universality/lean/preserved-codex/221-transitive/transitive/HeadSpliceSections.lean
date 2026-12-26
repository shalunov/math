import HeadOpenSections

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

theorem codeSplice (F : Finset I) {r t : α → Samples A}
    (hr : V T (fun p => (arrayBox A).c (r p))) (ht : V T (fun p => (arrayBox A).c (t p))) :
    V T (fun p => (arrayBox A).c (splice F (r p) (t p))) := by
  apply curryM (f:=fun p => splice F (r p) (t p))
  have mem : D A.toBox (fun i => i ∈ F) := by
    refine ⟨_,finite_code F A.c A.toBox.mem Z,fun i => ?_⟩
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨j,hj⟩ => A.inj hj ▸ j.property,fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  let P := T.prod A.toBox
  let B := (reals Z).toBox
  have i := V.snd T A.toBox
  have m := ((mem.comp (r:=Prod.snd) i).up B)
  have x := evalM (A:=A) (B:=reals Z) (f:=fun p : α × I => r p.1)
    (x:=Prod.snd) (hr.up A.toBox) i
  have y := evalM (A:=A) (B:=reals Z) (f:=fun p : α × I => t p.1)
    (x:=Prod.snd) (ht.up A.toBox) i
  apply V.of_def (r:=fun p : α × I => splice F (r p.1) (t p.1) p.2) B
  have v := V.snd P B
  apply ((m.and (v.eq (x.up B))).or (m.not.and (v.eq (y.up B)))).congr
  intro p
  by_cases h : p.1.2 ∈ F <;> simp [h,B,splice]

theorem near_splice {e : Numbering A} {F : Finset I} {k : ℕ} {a b r t : Samples A}
    (h : Near e k a r) (g : Near e k b t) : Near e k (splice F a b) (splice F r t) := by
  intro i hi j hj
  by_cases m : i ∈ F
  · simpa only [arr,splice,ite_eq_left m] using h i hi j hj
  · simpa only [arr,splice,ite_eq_right m] using g i hi j hj

theorem level_near {e : Numbering A} {w : Cover M} {n : ℕ} {r : Samples A}
    (hr : arr r ∈ opens e w n) : ∃ k, ∀ t, Near e k r t → arr t ∈ opens e w n := by
  obtain ⟨l,b,hb,q⟩ := hr
  exact ⟨l,fun t ht => ⟨l,b,hb,near_trans q ht⟩⟩

/-- Keep the same input r in the outer event and in the retained
coordinates of the inner event. No conditional measure is postulated. -/
theorem splice_sections (e : Numbering A) (F : Finset I) (w v : Cover M)
    (hw : Valid e .category w) (hv : Valid e .category v) :
    Typically e .category fun r => Typically e .category fun t =>
      Good e .category w (arr r) ∧ Good e .category v (arr (splice F r t)) := by
  let P := fun n (r t : Samples A) =>
    arr r ∈ opens e w n ∧ arr (splice F r t) ∈ opens e v n
  let G := arrayBox A
  let H := (N Z).prod G
  have n := (V.fst (N Z) G).up G
  have a := (V.snd (N Z) G).up G
  have b := V.snd H G
  have h := (codedLevel e w).comp (r:=fun p : (ℕ × Samples A) × Samples A =>
    (p.1.2,p.1.1)) (a.pairing n)
  have t := codeSplice F (r:=fun p : (ℕ × Samples A) × Samples A => p.1.2) (t:=Prod.snd) a b
  have g := (codedLevel e v).comp (r:=fun p : (ℕ × Samples A) × Samples A =>
    (splice F p.1.2 p.2,p.1.1)) (t.pairing n)
  have op (l : ℕ) (r u : Samples A) (hu : P l r u) :
      ∃ k, ∀ x y, Near e k r x → Near e k u y → P l x y := by
    obtain ⟨i,hi⟩ := level_near hu.1
    obtain ⟨j,hj⟩ := level_near hu.2
    exact ⟨max i j,fun x y hx hy => ⟨hi x (near_mono hx (le_max_left _ _)),
      hj _ (near_mono (near_splice hx hy) (le_max_right _ _))⟩⟩
  have dense (l k : ℕ) (r u : Samples A) :
      ∃ x y, Near e k r x ∧ Near e k u y ∧ P l x y := by
    obtain ⟨z,hz,hzw⟩ := (category_test _ _).mp hw l k r
    obtain ⟨j,hj⟩ := level_near hzw
    obtain ⟨q,hq,hqv⟩ := (category_test _ _).mp hv l (max k j) (splice F z u)
    have hx : Near e (max k j) z (splice F q z) := by
      intro i hi m hm
      by_cases f : i ∈ F
      · simpa only [arr,splice,ite_eq_left f] using hq i hi m hm
      · simp only [arr,splice,ite_eq_right f]
    have hy : Near e (max k j) u (splice F u q) := by
      intro i hi m hm
      by_cases f : i ∈ F
      · simp only [arr,splice,ite_eq_left f]
      · simpa only [arr,splice,ite_eq_right f] using hq i hi m hm
    have eq : splice F (splice F q z) (splice F u q) = q := by
      apply map_ext
      intro i
      by_cases f : i ∈ F <;> simp [splice,f]
    exact ⟨_,_,near_trans hz (near_mono hx (le_max_left _ _)),near_mono hy (le_max_left _ _),
      hj _ (near_mono hx (le_max_right _ _)),by rwa [eq]⟩
  obtain ⟨w',hw',h'⟩ := open_sections e e P (h.and g) op dense
  refine ⟨w',hw',fun r hr => ?_⟩
  obtain ⟨v',hv',g'⟩ := h' r hr
  exact ⟨v',hv',fun u hu => ⟨fun l => (g' u hu l).1,fun l => (g' u hu l).2⟩⟩

end InternalRHead
