import PosGood
import PosBlock
import PosCond

open Set
namespace FD

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]
  (D : Small X) (E : ∀ i, Setoid (X i)) {n m h : ℕ}

/-- A bad prefix class admits at least one offending representative. -/
def Fail (W O : Set (Part X univ)) (l : n < m) : Set (Q E (Iio m)) :=
  {u | ∃ r : Part X (Iio n), rest (Iio_subset_Iio l.le) u = q E r ∧
    ¬ D.N (Ico n m) (T D W O l r) ∧
    ¬ ∃ s, rest (show Ico n m ⊆ Iio m from Ico_subset_Iio_self) u = q E s ∧ s ∈ T D W O l r}

def Bad (W O : Set (Part X univ)) (l : n < m) :=
  {p : Part X (Iio n) × Part X (Ico n m) | ∃ r, q E p.1 = q E r ∧
    ¬ D.N (Ico n m) (T D W O l r) ∧ p.2 ∉ sat E (T D W O l r)}

omit [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem fail_pull (W O : Set (Part X univ)) (l : n < m) :
    q E ⁻¹' Fail D E W O l = extendN X l ⁻¹' Bad D E W O l := rfl

variable {D E} {W O : Set (Part X univ)}

theorem bad_borel (D : Small X) (b : CBE E) (hw : MeasurableSet W)
    (O : Set (Part X univ)) (l : n < m) : MeasurableSet (Bad D E W O l) := by
  obtain ⟨u,hu,eu⟩ := b.enumerate (finite_Iio n)
  obtain ⟨v,hv,ev⟩ := b.enumerate (finite_Ico n m)
  have ht := T_borel D hw O l
  have hp := (D.sec (Iio_union_Ico_eq_Iio l.le).symm
    ((Iio_disjoint_Ici le_rfl).mono_right Ico_subset_Ici_self) ht).1
  let A (i : ℕ) := {p : Part X (Iio n) × Part X (Ico n m) |
    ¬ D.N (Ico n m) (T D W O l (u i p.1))}
  let B (i j : ℕ) := {p : Part X (Iio n) × Part X (Ico n m) |
    v j p.2 ∈ T D W O l (u i p.1)}
  have ha (i) : MeasurableSet (A i) := (hu i |>.comp measurable_fst) hp
  have hb (i j) : MeasurableSet (B i j) :=
    (((hu i).comp measurable_fst).prodMk ((hv j).comp measurable_snd)) ht
  have e : Bad D E W O l = ⋃ i, A i \ ⋃ j, B i j := by
    ext p
    simp [Bad,A,B,sat,eu,ev]
  rw [e]
  exact MeasurableSet.iUnion fun i => (ha i).inter (MeasurableSet.iUnion (hb i)).compl

theorem bad_small (b : CBE E)
    (er : ∀ i ≥ h, Erg D E {i}) (hw : MeasurableSet W)
    (O : Set (Part X univ)) (a : h ≤ n) (l : n < m) (x : Part X (Iio n)) :
    D.N (Ico n m) {s | (x,s) ∈ Bad D E W O l} := by
  obtain ⟨u,_,eu⟩ := b.enumerate (finite_Iio n)
  let I := {k : ℕ // ¬ D.N (Ico n m) (T D W O l (u k x))}
  refine D.mono (T := ⋃ i : I, (sat E (T D W O l (u i.val x)))ᶜ) ?_ (D.union fun i => ?_)
  · rintro s ⟨r, e, ht, hs⟩
    obtain ⟨k,rfl⟩ := (eu x r).mp e
    exact mem_iUnion.mpr ⟨⟨k, ht⟩, hs⟩
  · exact saturate b (finite_Ico n m) (fun i hi => er i (a.trans hi.1))
      (measurable_prodMk_left (T_borel D hw O l)) i.property

theorem failure (b : CBE E)
    (er : ∀ i ≥ h, Erg D E {i}) (hw : MeasurableSet W)
    (O : Set (Part X univ)) (a : h ≤ n) (l : n < m) :
    MeasurableSet (q E ⁻¹' Fail D E W O l) ∧
    D.N (Iio m) (q E ⁻¹' Fail D E W O l) ∧
    ∀ r : Part X (Iio h), D.N (Ici h)
      {t | q E (pre m ((splitAtN X h).symm (r,t))) ∈ Fail D E W O l} := by
  have hb := bad_borel D b hw O l
  have hn := bad_small b er hw O a l
  rw [fail_pull]
  refine ⟨(extendN X l).measurable hb, ?_, cond_test D a l hb hn⟩
  apply (D.sec (Iio_union_Ico_eq_Iio l.le).symm
    ((Iio_disjoint_Ici le_rfl).mono_right Ico_subset_Ici_self) hb).2.mpr
  exact D.mono (fun r hr => (hr (hn r)).elim) (D.empty _)

#print axioms fail_pull
#print axioms bad_borel
#print axioms bad_small
#print axioms failure
end FD
