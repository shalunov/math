import IU862NativeCompactApprox

/-! Literal fixed-prefix sections of the finite clopen hulls,
including the one-row associativity needed for tail integration. -/
open IU16410 IU823FO IU821FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800

def SpliceValue (M : Model.{u}) (n : N M) (p t i : M.obj) :=
  if asN M i < n then read M p i else read M t (cut (asN M i) n).v

def Splice (M : Model.{u}) (n : N M) (p t : M.obj) :=
  InternalGraph M M.omega (SpliceValue M n p t)

variable {Γ : Type u} {A : Ctx M Γ}

theorem vSpliceValue {n : Γ → N M} {p t i : Γ → M.obj}
    (dn : Num A n) (dp : V A p) (dt : V A t) (di : V A i) :
    V A (fun x => SpliceValue M (n x) (p x) (t x) (i x)) :=
  V.ite ((Num.norm di).lt dn) (dp.rd di) (dt.rd ((Num.norm di).cut dn).v)

theorem splice_graph (n : N M) (p t : M.obj) :
    GraphOn M M.omega (Splice M n p t) (SpliceValue M n p t) :=
  internal_graph_spec (vSpliceValue (Num.const _) (V.const _) (V.const _) (V.root M))

theorem vSplice {n : Γ → N M} {p t : Γ → M.obj} (dn : Num A n) (dp : V A p) (dt : V A t) :
    V A (fun x => Splice M (n x) (p x) (t x)) := by
  apply V.spec (r:=fun x a => GraphOn M M.omega a (SpliceValue M (n x) (p x) (t x)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    exact ((V.last _).mem (V.const _)).and
      ((V.last A.up).up.eq ((V.last _).ord (vSpliceValue dn.up.up.up dp.up.up.up dt.up.up.up (V.last _))))
  · exact fun x a => ⟨fun h => M.ext _ _ fun z => (h z).trans (splice_graph _ _ _ z).symm,
      by rintro rfl; exact splice_graph _ _ _⟩

theorem splice_read (n i : N M) (p t : M.obj) :
    read M (Splice M n p t) i.v =
      if i < n then read M p i.v else read M t (cut i n).v := by
  rw [at_read (splice_graph n p t) i.ok,SpliceValue,asN_v]

theorem splice_in_raw (n : N M) {p t : M.obj}
    (hp : M.mem p (RawSpace M n.v)) (ht : M.mem t (RawSpace M M.omega)) :
    M.mem (Splice M n p t) (RawSpace M M.omega) := by
  apply (rawSpace_spec _ _).mpr (maps_of_graph (splice_graph _ _ _) ?_)
  intro i hi
  let j : N M := ⟨i,hi⟩
  change M.mem (SpliceValue M n p t j.v) (C M)
  rw [SpliceValue,asN_v]
  split
  · exact ((rawSpace_spec _ _).mp hp).2 _ ‹_›
  · exact ((rawSpace_spec _ _).mp ht).2 _ (cut j n).ok

theorem cut_plus_right (i n : N M) : cut (plus i n) n = i := by
  apply D.ind (r:=fun n => cut (plus i n) n = i) _
    (by rw [p0,cut0]) _ n
  · let j := Num.norm (V.root M)
    exact (((Num.const i).add j).cut j).eq (Num.const i)
  · intro j ih
    rwa [ps,cutss]

theorem splice_read_tail (n i : N M) (p t : M.obj) :
    read M (Splice M n p t) (plus i n).v = read M t i.v := by
  rw [splice_read,ite_eq_right (nlt (leQ _ _)),cut_plus_right]

theorem cut_le_first (i n : N M) : cut i n ≤ i := by
  apply D.ind (r:=fun n => cut i n ≤ i) _ (by rw [cut0]; exact refl _) _ n
  · let j := Num.norm (V.root M)
    exact ((Num.const i).cut j).le (Num.const i)
  · intro j h
    rw [cuts]
    apply ll _ h
    rcases casesN (cut i j) with e|⟨q,e⟩
    · rw [e,pred0]
      exact refl _
    · rw [e,pred_s]
      exact .inr (next _)

theorem splice_grid {k n : N M} {p q t u : M.obj}
    (head : GridAgree M k p q) (tail : GridAgree M k t u) :
    GridAgree M k (Splice M n p t) (Splice M n q u) := by
  intro i j hi hj
  rw [splice_read,splice_read]
  by_cases h : i < n
  · rw [ite_eq_left h,ite_eq_left h]
    exact head i j hi hj
  · rw [ite_eq_right h,ite_eq_right h]
    exact tail (cut i n) j (llt (cut_le_first _ _) hi) hj

theorem splice_one_assoc (n : N M) (p a t : M.obj) :
    Splice M n p (Splice M 1 (Append M 0 M.empty a) t) =
      Splice M (S n) (Append M n p a) t := by
  apply M.ext
  intro z
  rw [splice_graph,splice_graph]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  let j : N M := ⟨i,hi⟩
  have q : SpliceValue M n p (Splice M 1 (Append M 0 M.empty a) t) j.v =
      SpliceValue M (S n) (Append M n p a) t j.v := by
    simp only [SpliceValue,asN_v]
    by_cases h : j < n
    · rw [ite_eq_left h,ite_eq_left (ltS.mpr (.inr h)),at_read (append_graph _ _ _) (ltS.mpr (.inr h))]
      unfold AppValue
      rw [ite_eq_right (fun e => ne_of_lt h (N.ext e))]
    · by_cases eq : j = n
      · rw [eq,ite_eq_right (ir n),ite_eq_left (next n),(cut_le n n).mpr (refl n),
          splice_read,ite_eq_left (show (0 : N M) < 1 from next 0),at_read (append_graph _ _ _) (next n),
          at_read (append_graph _ _ _) (next (0 : N M))]
        simp [AppValue]
      · have nltj : n < j := (split_lt j n).resolve_left h |>.resolve_left (Ne.symm eq)
        rw [ite_eq_right h,ite_eq_right (nlt (Sle.mpr nltj)),splice_read]
        have z : cut j n ≠ 0 := fun ez => nlt ((cut_le j n).mp ez) nltj
        have notOne : ¬ cut j n < (1 : N M) := fun a =>
          z ((ltS.mp (show cut j n < S 0 from a)).resolve_right (lt0 _))
        rw [ite_eq_right notOne,cuts j n,show (1 : N M) = S 0 from rfl,cuts _ (0 : N M),cut0]
  rw [q]

def Section (M : Model.{u}) (n : N M) (p K : M.obj) :=
  collect M fun t => M.mem t (RawSpace M M.omega) ∧ M.mem (Splice M n p t) K

theorem section_spec (n : N M) (p K t : M.obj) :
    M.mem t (Section M n p K) ↔ M.mem t (RawSpace M M.omega) ∧ M.mem (Splice M n p t) K :=
  collect_spec _ (sep _ ((vSplice (Num.const n) (V.const p) (V.root M)).mem (V.const K))) _

theorem vSection {n : Γ → N M} {p K : Γ → M.obj}
    (dn : Num A n) (dp : V A p) (dK : V A K) : V A (fun x => Section M (n x) (p x) (K x)) := by
  apply V.spec (r:=fun x S => ∀ t, M.mem t S ↔ M.mem t (RawSpace M M.omega) ∧
    M.mem (Splice M (n x) (p x) t) (K x))
  · apply D.all
    exact ((V.last _).mem (V.last A).up).iff (((V.last _).mem (V.const _)).and
      ((vSplice dn.up.up dp.up.up (V.last _)).mem dK.up.up))
  · exact fun x S => ⟨fun h => M.ext _ _ fun z => (h z).trans (section_spec _ _ _ _).symm,
      by rintro rfl; exact section_spec _ _ _⟩

theorem section_one_row (n : N M) {p a K : M.obj} (ha : M.mem a (C M)) :
    Section M 1 (Append M 0 M.empty a) (Section M n p K) =
      Section M (S n) (Append M n p a) K := by
  have e : M.mem (Append M 0 M.empty a) (RawSpace M (1 : N M).v) := by
    apply (rawSpace_spec _ _).mpr (maps_of_graph (append_graph _ _ _) ?_)
    intro i hi
    rcases (succ_mem_iff (0 : N M) i).mp hi with rfl|h
    · simpa [AppValue] using ha
    · exact (M.empty_spec _ h).elim
  apply M.ext
  intro r
  rw [section_spec,section_spec,section_spec]
  apply and_congr_right
  intro h
  rw [and_iff_right (splice_in_raw _ e h),splice_one_assoc]

theorem section_grid_decided {K p : M.obj} {k n : N M}
    (g : GridDecided M K k) (hp : M.mem p (RawSpace M n.v)) :
    GridDecided M (Section M n p K) k := by
  refine ⟨fun _ h => ((section_spec _ _ _ _).mp h).1,?_⟩
  intro r s hr hs agree
  rw [section_spec,section_spec,and_iff_right hr,and_iff_right hs]
  exact g.2 _ _ (splice_in_raw _ hp hr) (splice_in_raw _ hp hs)
    (splice_grid (grid_refl _ _) agree)

theorem section_same_prefix_grid {K p q : M.obj} {n k : N M}
    (g : GridDecided M K k) (hp : M.mem p (RawSpace M n.v)) (hq : M.mem q (RawSpace M n.v))
    (eq : GridAgree M k p q) : Section M n p K = Section M n q K := by
  apply M.ext
  intro t
  rw [section_spec,section_spec]
  exact and_congr_right fun h => g.2 _ _ (splice_in_raw _ hp h) (splice_in_raw _ hq h)
    (splice_grid eq (grid_refl _ _))

theorem section_of_intersection {K O p : M.obj} {n : N M} (c : CodedClosedRows M K O)
    (sub : M.sub K (RawSpace M M.omega)) (t : M.obj) :
    M.mem t (Section M n p K) ↔ ∀ k : N M, M.mem t (Section M n p (GridHull M K k)) := by
  constructor
  · intro h k
    obtain ⟨raw,e⟩ := (section_spec _ _ _ _).mp h
    exact (section_spec _ _ _ _).mpr ⟨raw,(gridHull_intersection c sub _).mp e k⟩
  · intro h
    have raw := ((section_spec n p _ t).mp (h 0)).1
    exact (section_spec _ _ _ _).mpr ⟨raw,(gridHull_intersection c sub _).mpr
      (fun k => ((section_spec _ _ _ _).mp (h k)).2)⟩

def ApproxSectionBank (M : Model.{u}) (n : N M) (p K : M.obj) :=
  InternalGraph M M.omega (fun i => Section M n p (GridHull M K (asN M i)))

theorem approxSectionBank_read (n k : N M) (p K : M.obj) :
    read M (ApproxSectionBank M n p K) k.v = Section M n p (GridHull M K k) := by
  have h : GraphOn M M.omega (ApproxSectionBank M n p K)
      (fun i => Section M n p (GridHull M K (asN M i))) :=
    internal_graph_spec (vSection (Num.const n) (V.const p) (vGridHull K (Num.norm (V.root M))))
  rw [at_read h k.ok,asN_v]

theorem approxSectionBank_decreasing (n : N M) (p K : M.obj) {i j : N M} (h : i ≤ j) :
    M.sub (read M (ApproxSectionBank M n p K) j.v) (read M (ApproxSectionBank M n p K) i.v) := by
  intro t a
  rw [approxSectionBank_read,section_spec] at a ⊢
  exact ⟨a.1,gridHull_decreasing K h _ a.2⟩

end IU862.Native.Iteration.Raw
end
