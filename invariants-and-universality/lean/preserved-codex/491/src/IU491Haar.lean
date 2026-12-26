import IU491Flips

/-! Select a strictly increasing sequence of coordinates with one fixed
positive margin. Select a point in the limiting compact by cylinder mass. -/
namespace InvariantsUniversality.JPCube.Effective.Haar
open Set MeasureTheory JP491EffectiveSeparation Computable
open scoped ENNReal

abbrev Stage := ℕ × List ℕ
variable {J : Type*} {col : ℕ → J}

def allowed (col : ℕ → J) (r : RealVar) (n : ℕ) (s : Stage) (b : ℕ) : Prop :=
  s.1 ≤ b ∧ col b = col n.unpair.1 ∧ eps (choice r).2 < fairHaar (escape (bad r) (b :: s.2))ᶜ

noncomputable def pick (col : ℕ → J) (r : RealVar) (n : ℕ) (s : Stage) : ℕ :=
  least (allowed col r n s)
noncomputable def walk (col : ℕ → J) (r : RealVar) : ℕ → Stage :=
  Nat.rec ((0, []) : Stage) fun n s => (pick col r n s + 1, pick col r n s :: s.2)
noncomputable def bits (col : ℕ → J) (r : RealVar) (n : ℕ) : ℕ :=
  pick col r n (walk col r n)
def fail (col : ℕ → J) (r : RealVar) (n : ℕ) : Space :=
  escape (bad r) (walk col r n).2
def outside (col : ℕ → J) (r : RealVar) : Space :=
  ⋃ n, fail col r n

theorem large_fn {α : Type} [Primcodable α] {U : RealVar → α → Space} (h : AO U)
    {k : RealVar → α → ℕ} (hk : Fn k) :
    Ar (fun r x => eps (k r x) < fairHaar (U r x)ᶜ) :=
  ((Fn.lift Computable.id).pair hk).subst ((h.sub fst).large snd)

theorem pick_ar (hr : RecursiveColumns col) :
    Fn (fun r (z : ℕ × Stage) => pick col r z.1 z.2) := by
  unfold pick
  apply Fn.least
  unfold allowed
  refine (Ar.le (fst.comp (snd.comp fst)) snd).conj ?_
  refine (Ar.sub (Ar.atom hr) (snd.pair (fst.comp (unpair.comp (fst.comp fst))))).conj ?_
  exact large_fn (escape_ar bad_ar (list_cons.comp snd (snd.comp (snd.comp fst))))
    ((choice_ar.sub (const ())).map snd)

theorem walk_ar (hr : RecursiveColumns col) : Fn (walk col) := by
  unfold walk
  apply Fn.iter
  · exact Fn.lift (const _)
  · exact ((pick_ar hr).map succ).pair ((pick_ar hr).map₂ (Fn.lift (snd.comp snd)) list_cons)

theorem bits_ar (hr : RecursiveColumns col) : Fn (bits col) :=
  (pick_ar hr).comp ((Fn.lift Computable.id).pair (walk_ar hr))

theorem outside_ar (hr : RecursiveColumns col) :
    AO (fun r (_ : Unit) => outside col r) := by
  have h : AO (fun r (l : List ℕ) => escape (bad r) l) := escape_ar bad_ar Computable.id
  unfold outside
  apply AO.sup
  exact (h.subst ((walk_ar hr).map snd)).sub snd

theorem fail_mono (col : ℕ → J) (r : RealVar) : Monotone (fail col r) := by
  apply monotone_nat_of_le_succ
  intro n
  change fail col r n ⊆ escape (bad r) (bits col r n :: (walk col r n).2)
  rw [escape_cons]
  exact subset_union_left

theorem fail_zero (col : ℕ → J) (r : RealVar) : fail col r 0 = bad r :=
  escape_nil _

theorem limit_pos (hc : ColumnInfinite col) (r : RealVar)
    (hs : eps (choice r).2 < fairHaar (bad r)ᶜ) :
    LocalFree col (range (bits col r)) ∧ 0 < fairHaar (outside col r)ᶜ := by
  have available (n : ℕ) (s : Stage) (h : eps (choice r).2 < fairHaar (escape (bad r) s.2)ᶜ) :
      allowed col r n s (pick col r n s) := by
    apply least_spec
    obtain ⟨d,hd⟩ := far_flip (escape_open (bad_ar.op r ()) s.2) h
    obtain ⟨b,hb,he⟩ := exists_bit_ge hc (col n.unpair.1) (max d s.1)
    refine ⟨b,(le_max_right _ _).trans hb,he,?_⟩
    rw [escape_cons]
    exact hd b ((le_max_left _ _).trans hb)
  have bound (n : ℕ) : eps (choice r).2 < fairHaar (fail col r n)ᶜ := by
    induction n with
    | zero => rwa [fail_zero]
    | succ n ih => exact (available n (walk col r n) ih).2.2
  have ok (n : ℕ) := available n (walk col r n) (bound n)
  have mono : StrictMono (bits col r) := strictMono_nat_of_lt_succ fun n => (ok (n+1)).1
  refine ⟨range_bits_locally_free col (columns_onto hc) mono.injective
    (fun n => (ok n).2.1), (eps_pos (choice r).2).trans_le ?_⟩
  have anti : Antitone (fun n => (fail col r n)ᶜ) :=
    fun _ _ h => compl_subset_compl.mpr (fail_mono col r h)
  have ho (n : ℕ) : IsOpen (fail col r n) := escape_open (bad_ar.op r ()) _
  rw [outside, compl_iUnion, anti.measure_iInter
    (fun n => (ho n).isClosed_compl.measurableSet.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n => (bound n).le

theorem limit_flip (col : ℕ → J) (r : RealVar) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i ∈ range (bits col r)) {x : Cantor} (hx : x ∈ (outside col r)ᶜ) :
    flip S x ∈ (outside col r)ᶜ := by
  have prev (m n : ℕ) (h : m < n) : bits col r m ∈ (walk col r n).2 := by
    induction n with
    | zero => omega
    | succ n ih =>
      change bits col r m ∈ bits col r n :: (walk col r n).2
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | l
      · simp [e]
      · exact List.mem_cons_of_mem _ (ih l)
  have captured : ∃ N, ∀ n ≥ N, ∀ i ∈ S, i ∈ (walk col r n).2 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨m,rfl⟩ := hs i (Finset.mem_insert_self _ _)
      obtain ⟨N,hN⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
      refine ⟨max (m+1) N, fun n hn j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact prev _ _ ((le_max_left _ _).trans hn)
      · exact hN n ((le_max_right _ _).trans hn) _ h
  obtain ⟨N,hN⟩ := captured
  intro he
  obtain ⟨n,hn⟩ := mem_iUnion.mp he
  obtain ⟨y,hy,he⟩ := fail_mono col r (le_max_left n N) hn
  apply hx
  refine mem_iUnion.mpr ⟨max n N, y,hy,fun i hi => ?_⟩
  have g : i ∉ S := fun hi' => hi (hN _ (le_max_right _ _) i hi')
  simpa [flip,g] using he i hi

theorem limit_cube (col : ℕ → J) (r : RealVar) {x : Cantor} (hx : x ∈ (outside col r)ᶜ) :
    cube x (range (bits col r)) ⊆ (outside col r)ᶜ := by
  have ho : IsOpen (outside col r) := isOpen_iUnion fun n => escape_open (bad_ar.op r ()) _
  intro y hy he
  obtain ⟨n,_,h⟩ := exists_prefix ho he 0
  let S := (Finset.range n).filter (fun i => x i ≠ y i)
  have hs : ∀ i ∈ S, i ∈ range (bits col r) := by
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (hy i hn).symm
  apply limit_flip col r S hs hx
  apply h
  refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
  simp only [flip, S, Finset.mem_filter, Finset.mem_range.mpr hi, true_and]
  cases x i <;> cases y i <;> simp

noncomputable def digit (U : Space) (w : W) : Bool :=
  least (fun b => 0 < fairHaar (Uᶜ ∩ cyl (w ++ [b])))
noncomputable def path (U : Space) : ℕ → W :=
  Nat.rec ([] : W) fun _ w => w ++ [digit U w]
noncomputable def point (U : Space) : Cantor := fun i => digit U (path U i)

theorem pos_ar {α : Type} [Primcodable α] {U : RealVar → α → Space} (hu : AO U)
    {w : α → W} (hw : Computable w) :
    Ar (fun r x => 0 < fairHaar ((U r x)ᶜ ∩ cyl (w x))) :=
  (hu.union (AO.cyl hw).exterior).positive.equiv fun _ x => by
    rw [compl_union, (cylClosed (w x)).isOpen_compl.interior_eq, compl_compl]

theorem point_ar {U : RealVar → Space} (hu : AO (fun r (_ : Unit) => U r)) :
    Fn (fun r => point (U r)) := by
  have hd : Fn (fun r => digit (U r)) := by
    unfold digit
    apply Fn.least
    exact pos_ar (hu.sub (const ())) (list_concat.comp fst snd)
  have hp : Fn (fun r => path (U r)) := by
    unfold path
    apply Fn.iter
    · exact Fn.lift (const [])
    · exact (Fn.lift snd).map₂ (k := fun l b => l ++ [b]) (hd.sub snd) list_concat
  exact hd.comp hp

theorem point_mem {U : Space} (ho : IsOpen U) (hp : 0 < fairHaar Uᶜ) : point U ∈ Uᶜ := by
  have pos (n : ℕ) : 0 < fairHaar (Uᶜ ∩ cyl (path U n)) := by
    induction n with
    | zero =>
      change 0 < fairHaar (Uᶜ ∩ cyl [])
      simpa [cyl]
    | succ n ih =>
      apply least_spec (p := fun b => 0 < fairHaar (Uᶜ ∩ cyl (path U n ++ [b])))
      by_contra! h
      rw [cyl_split, inter_union_distrib_left,
        measure_union_null (le_zero_iff.mp (h false)) (le_zero_iff.mp (h true))] at ih
      exact lt_irrefl _ ih
  have eq (n : ℕ) : word (point U) n = path U n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (List.range n.succ).map (point U) = _
      rw [List.range_succ, List.map_append]
      change word (point U) n ++ [point U n] = _
      rw [ih]
      rfl
  intro h
  obtain ⟨n,_,hn⟩ := exists_prefix ho h 0
  have sub : Uᶜ ∩ cyl (path U n) ⊆ ∅ := by
    rw [← eq, cylWord]
    exact fun _ hx => (hx.1 (hn hx.2)).elim
  exact (pos n).ne' (measure_mono_null sub measure_empty)

theorem effective {c : Code} (h : WellFounded (Child c)) (cc : Computable c)
    (hc : ColumnInfinite col) (hr : RecursiveColumns col) (hp : 0 < fairHaar (denote c h [])) :
    ∃ a F, LocalFree col F ∧ cube a F ⊆ denote c h [] ∧ Hyperarithmetic (assignment a F) := by
  have out := assignment_fn (point_ar (outside_ar hr)) (bits_ar hr)
  obtain ⟨r, e, hyp⟩ := inner_history h (local_update c) (update_ar cc) _ out
  obtain ⟨_, sub, hs⟩ := compact_start h r e hp
  obtain ⟨hf, pos⟩ := limit_pos hc r hs
  have base : bad r ⊆ outside col r := by
    rw [← fail_zero col r]
    exact subset_iUnion _ 0
  have hx := point_mem ((outside_ar hr).op r ()) pos
  exact ⟨_, _, hf, (limit_cube col r hx).trans ((compl_subset_compl.mpr base).trans sub), hyp⟩

end InvariantsUniversality.JPCube.Effective.Haar
