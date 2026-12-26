import IU491Counts

/-! Arithmetic regularization for Haar measure. A pair of open codes
represents an open superset and the complement of the inner compact. -/
namespace InvariantsUniversality.JPCube.Effective.Haar
open Set MeasureTheory Filter Topology JP491EffectiveSeparation Computable
open scoped ENNReal

abbrev Index := ℕ × Bool
abbrev Pair := Addr × ℕ

def Approximates (A U V : Space) (k : ℕ) : Prop :=
  A ⊆ U ∧ Aᶜ ⊆ V ∧ fairHaar (U ∩ V) < eps k

def tailOpen (V : ℕ → Space) (n : ℕ) : Space := ⋂ i : Fin n, V i

theorem tail_mem (V : ℕ → Space) (n : ℕ) (x : Cantor) :
    x ∈ tailOpen V n ↔ ∀ i, i < n → x ∈ V i :=
  mem_iInter.trans ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h _ i.isLt⟩

theorem tail_ar {α : Type} [Primcodable α] {V : RealVar → α → ℕ → Space}
    (h : AO (fun r (z : α × ℕ) => V r z.1 z.2)) {m : α → ℕ} (hm : Computable m) :
    AO (fun r x => tailOpen (V r x) (m x)) := by
  refine ⟨fun r x => isOpen_iInter_of_finite fun i => h.op r (x, i.val), ?_⟩
  refine Ar.equiv (p := fun r (z : α × W) => ∀ i : ℕ, i < m z.1 → cyl z.2 ⊆ V r z.1 i)
    ?_ ?_
  · apply Ar.all
    exact (Ar.lt snd (hm.comp (fst.comp fst))).imp
      (h.cov.sub (((fst.comp fst).pair snd).pair (snd.comp fst)))
  · intro r z
    exact ⟨fun g x hx => (tail_mem _ _ _).mpr fun i hi => g i hi hx,
      fun g i hi x hx => (tail_mem _ _ _).mp (g hx) i hi⟩

theorem sum_eps (k : ℕ) : (∑' i : ℕ, eps (k+2+i)) < eps k := by
  have e : (∑' i : ℕ, eps (k+2+i)) = eps (k+1) := by
    simp only [eps, pow_add (2⁻¹ : ℝ≥0∞) (k+2), ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric_two, mul_two]
    exact eps_half (k+1)
  rw [e]
  have hf : eps (k+1) ≠ ∞ := (ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (by simp))).ne
  exact (show eps (k+1) < eps (k+1) + eps (k+1) by
    simpa using ENNReal.add_lt_add_left hf (eps_pos (k+1))).trans_eq (eps_half k)

theorem cutoff_exists (U V : ℕ → Space) (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i))
    (k : ℕ) (he : ∀ i, fairHaar (U i ∩ V i) < eps (k+2+i)) :
    ∃ m, fairHaar ((⋃ i, U i) ∩ tailOpen V m) < eps k := by
  let B := fun m => (⋃ i, U i) ∩ tailOpen V m
  have dec : Antitone B := by
    intro m n h x hx
    exact ⟨hx.1, (tail_mem _ _ _).mpr fun i hi =>
      (tail_mem _ _ _).mp hx.2 i (hi.trans_le h)⟩
  have sub : (⋂ m, B m) ⊆ ⋃ i, U i ∩ V i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0).1
    exact mem_iUnion.mpr ⟨i, hi, (tail_mem _ _ _).mp (mem_iInter.mp hx (i+1)).2 i
      (Nat.lt_succ_self _)⟩
  have small : fairHaar (⋂ m, B m) < eps k := by
    refine (measure_mono sub).trans_lt ((measure_iUnion_le _).trans_lt ?_)
    exact (ENNReal.tsum_le_tsum fun i => (he i).le).trans_lt (sum_eps k)
  have op (m) : IsOpen (B m) := (isOpen_iUnion hu).inter
    (isOpen_iInter_of_finite fun i => hv i.val)
  rw [dec.measure_iInter (fun i => (op i).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩] at small
  exact iInf_lt_iff.mp small

def outer (T : Table Index) (z : Pair) : Space :=
  ⋃ i : ℕ, T (z.1 ++ [i]) (z.2 + 2 + i, true)

def missing (T : Table Index) (z : Pair) (m : ℕ) : Space :=
  tailOpen (fun i => T (z.1 ++ [i]) (z.2 + 2 + i, false)) m

noncomputable def cutoff (T : Table Index) (z : Pair) : ℕ :=
  least (fun m => fairHaar (outer T z ∩ missing T z m) < eps z.2)

noncomputable def update (c : Code) (T : Table Index) (a : Addr) (i : Index) : Space :=
  let z := (a, i.1)
  if c a = none then
    if i.2 = true then outer T z else missing T z (cutoff T z)
  else if c a = some none then T (a ++ [0]) (i.1, !i.2)
  else if i.2 = true then cyl (payload (c a)) else interior (cyl (payload (c a)))ᶜ

theorem local_update (c : Code) : Local c (update c) := by
  intro a T U eq
  funext i
  by_cases he : c a = none
  · have sub (j : ℕ) := eq (a ++ [j]) ⟨j,rfl,.inl he⟩
    simp only [update, he, ↓reduceIte, cutoff, outer, missing, sub]
  · by_cases hg : c a = some none
    · simp [update, hg, eq _ ⟨0, rfl, .inr ⟨hg,rfl⟩⟩]
    · simp [update, he, hg]

theorem outer_ar : AO (fun r => outer (table Index r)) := by
  unfold outer
  apply AO.sup
  exact lookupOpen (list_concat.comp (fst.comp fst) snd)
    ((Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (snd.comp fst) (const 2)) snd).pair (const true))

theorem missing_ar : AO (fun r (z : Pair × ℕ) => missing (table Index r) z.1 z.2) := by
  unfold missing
  apply tail_ar _ snd
  exact lookupOpen (list_concat.comp (fst.comp (fst.comp fst)) snd)
    ((Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (snd.comp (fst.comp fst)) (const 2)) snd).pair (const false))

theorem cutoff_ar : Fn (fun r => cutoff (table Index r)) := by
  unfold cutoff
  apply Fn.least
  exact ((outer_ar.sub fst).inter missing_ar).small (snd.comp fst)

theorem update_ar {c : Code} (cc : Computable c) :
    AO (fun r (z : Addr × Index) => update c (table Index r) z.1 z.2) := by
  have pr : Computable (fun z : Addr × Index => (z.1,z.2.1)) := fst.pair (fst.comp snd)
  have bit : Ar (fun _ (z : Addr × Index) => z.2.2 = true) := Ar.eq (snd.comp snd) (const true)
  have leaf := AO.cyl ((pay_comp.comp cc).comp (Computable.fst (β := Index)))
  unfold update
  apply AO.ite (Ar.eq (cc.comp fst) (const none))
  · apply AO.ite bit
    · exact outer_ar.sub pr
    · have g := (Fn.lift pr).pair (cutoff_ar.sub pr)
      have l := missing_ar.subst g
      exact l
  apply AO.ite (Ar.eq (cc.comp fst) (const (some none)))
  · exact lookupOpen (list_concat.comp fst (const 0))
      ((fst.comp snd).pair (Primrec.not.to_comp.comp (snd.comp snd)))
  exact AO.ite bit leaf leaf.exterior

theorem regular {c : Code} (h : WellFounded (Child c)) (r : RealVar)
    (e : table Index r = update c (table Index r)) (a : Addr) (k : ℕ) :
    Approximates (denote c h a) (table Index r a (k,true)) (table Index r a (k,false)) k := by
  let T := table Index r
  have eq (b : Addr) (i : Index) : T b i = update c T b i := congrFun (congrFun e b) i
  change Approximates _ (T _ _) (T _ _) _
  induction a using h.induction generalizing k with
  | h a ih =>
    rw [eq a (k,true), eq a (k,false)]
    cases he : c a with
    | some l =>
      cases l with
      | some w =>
        rw [denote_cylinder _ _ _ _ he]
        simp only [update, he, reduceCtorEq, ↓reduceIte, payload, Option.getD_some,
          Bool.false_eq_true, (cylClosed w).isOpen_compl.interior_eq]
        change Approximates (cyl w) (cyl w) (cyl w)ᶜ k
        exact ⟨Subset.rfl, Subset.rfl, by simpa using eps_pos k⟩
      | none =>
        rw [denote_compl _ _ _ he]
        simp only [update, he, reduceCtorEq, ↓reduceIte, Bool.not_true, Bool.not_false]
        obtain ⟨h₁,h₂,h₃⟩ := ih _ ⟨0,rfl,.inr ⟨he,rfl⟩⟩ k
        exact ⟨h₂, by simpa, by rwa [inter_comm]⟩
    | none =>
      rw [denote_union _ _ _ he]
      simp only [update, he, ↓reduceIte, Bool.false_eq_true]
      have sub (i : ℕ) := ih _ ⟨i,rfl,.inl he⟩ (k+2+i)
      refine ⟨iUnion_mono fun i => (sub i).1, ?_, ?_⟩
      · intro x hx
        exact (tail_mem _ _ _).mpr fun i _ => (sub i).2.1 fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)
      · exact least_spec (p := fun m => fairHaar (outer T (a,k) ∩ missing T (a,k) m) < eps k)
          (cutoff_exists _ _ (fun _ => gen_open _) (fun _ => gen_open _) k
            (fun i => (sub i).2.2))

end InvariantsUniversality.JPCube.Effective.Haar
