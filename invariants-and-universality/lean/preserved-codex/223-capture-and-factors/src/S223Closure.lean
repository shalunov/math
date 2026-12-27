import S223Transfer
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

/-- On a genuine reader, positive resampling probability is full.
This formulation also detects every proposed smaller factor. -/
theorem resample_full (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (s : Reads M I K a Y) (hi : M.mem i K) :
    Typical M (extended M I) (changed M I a Y i) := by
  have v := fresh_avoids (fair_facts_of_ad M ad) c y a i
  apply (typical_pair v (new_typical (read_exact s) i)).imp
  rintro r _ ⟨off,h⟩ eq
  have l := ((h i).mp hi).2
  rw [X,replace_at (s.1.1 _ hi),ite_eq_left rfl,← eq] at l
  exact off l

theorem resample_mask (s : Reads M I K a Y) (i : M.obj) (hi : ¬ M.mem i K) :
    Typical M (extended M I) (fun r => ¬changed M I a Y i r) := by
  obtain ⟨k,B,p⟩ := s
  apply (typical_pair (old_typical p) (new_typical p i)).imp
  rintro r _ ⟨u,v⟩ ne
  have h := (u.2 _).mpr rfl
  rw [unchanged_elsewhere k hi] at h
  exact ne ((v.2 _).mp h)

theorem exact_resampling (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (s : Reads M I K a Y) (i : M.obj) :
    M.mem i K ↔ Positive M (extended M I) (changed M I a Y i) := by
  rw [pos_iff]
  constructor
  · intro hi
    exact pos_iff.mp (tpPos (ext_countable c) (resample_full ad c y s hi))
  exact fun u => byContradiction (fun n => u (resample_mask s i n))

theorem least_mask (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (s : Reads M I K a Y) (v : M.sub F I)
    (t : Typical M I (fun r => Output M I a Y r = Output M F a G r)) :
    M.sub K F := by
  intro i hi
  apply byContradiction
  intro n
  obtain ⟨r,_,q,u,w⟩ := witness (ext_countable c)
    (typical_pair (resample_full ad c y s hi) (typical_pair (old_typical t) (new_typical t i)))
  apply q
  rw [u,w]
  unfold Output
  apply congrArg (read M G)
  apply draw_congr
  intro j hj
  rw [restrict_at (v j hj),replace_at (v j hj),
    ite_eq_right (show j ≠ i from fun e => n (e ▸ hj))]

def Least (M : Model.{u}) (I J a H S₀ : M.obj) :=
  ∀ j, M.mem j J → ∀ F G, M.sub F I →
    Typical M I (fun r => Output M I a (read M H j) r = Output M F a G r) →
    M.sub (read M S₀ j) F

theorem close_readers (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (a : M.obj)
    (h : ∀ j, M.mem j J → ∃ K, Reads M I K a (read M H j)) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ Path.Conclusion M I J a H S₀ := by
  obtain ⟨S₀,s⟩ := support_graph c h
  refine ⟨S₀,s,fun j hj i _ => exact_resampling ad c (f j hj) (s.2 j hj) i,?_,
    from_readers ad c q f s⟩
  exact fun j hj _ _ => least_mask ad c (f j hj) (s.2 j hj)

/-- No general infinite real-list capture premise for the degree-valued family. -/
theorem from_slices (ad : AD M) (sl : FiniteSlices M)
    (c : CountableIn M I) (q : CountableIn M J) (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ Path.Conclusion M I J a H S₀ :=
  close_readers ad c q f a (fun _ hj => countable_reader ad sl c (f _ hj) a)

theorem conclusion_or_obstruction (ad : AD M) (c : CountableIn M I)
    (q : CountableIn M J) (a : M.obj) (f : Family M I J H) :
    (∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ Path.Conclusion M I J a H S₀) ∨ Obstructed M :=
  (finite_slices_or_obstruction M ad).imp_left (fun s => from_slices ad s c q a f)

end IU223FO.Slice
