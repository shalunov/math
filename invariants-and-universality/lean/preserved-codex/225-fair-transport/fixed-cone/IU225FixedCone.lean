import IU225Transport

open IU16410 IU823FO Classical
noncomputable section

namespace IU225.FixedCone

universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

open IU225.Avoid IU225.Shuffle

/-- The explicit geometric reserve for any internal precision, including
nonstandard precisions and nonstandard finite truncations. -/
theorem geometric_reserve {l : M.obj} (k b n : N M)
    (e : ∀ i, val M l i = plus k (S i)) (h : plus k n ≤ b) :
    plus (cost M.omega l b n) (powTwo (cut b (plus k n))) = powTwo (cut b k) := by
  apply D.ind (r:=fun n => plus k n ≤ b →
    plus (cost M.omega l b n) (powTwo (cut b (plus k n))) = powTwo (cut b k)) _ _ _ n h
  · unfold cost Has powTwo; fx
  · intro _
    rw [costZ,zp,p0]
  · intro i ih hi
    have a : plus k i < b := Sle.mp (by simpa only [ps] using hi)
    rw [costS,ite_eq_left (show Has M.omega i from i.ok),e,ps,IU863.assoc]
    change plus (cost M.omega l b i) (twice (powTwo (cut b (S (plus k i))))) = _
    rw [pay a]
    exact ih (.inr a)

/-- The original IU225 internal tape law gives zero mass to every family
of tapes listed by a single internal graph. This is Full, not just
the negation of fullness of the bad event. -/
theorem full_of_roster {P : Real M → Prop} (f : Fn M) (hf : Inside f)
    (exhaust : ∀ r, ¬ P r → ∃ i, ∀ j, IU823FO.bit r j = f (cp i j)) : Full P := by
  intro k
  obtain ⟨l,e⟩ := code (M:=M) (f:=fun i => plus k (S i)) (by fd)
  obtain ⟨g,rfl⟩ := hf.repr
  let Q : N M → Prop := fun p => val M g p ≠ 0
  have seen (p : N M) : Has (collect M Q) p ↔ Q p :=
    collect_spec (P:=Q) (by unfold Q; fd) p
  refine ⟨M.omega,l,collect M Q,?_,?_⟩
  · intro n
    refine ⟨plus k n,leP _ _,fun i hi => ?_,?_⟩
    · rw [e]
      exact monoR _ (Sle.mpr hi)
    · exact ll (leP _ _) (.inl (geometric_reserve k (plus k n) n (congrFun e) (refl _)))
  · intro r bad
    obtain ⟨i,h⟩ := exhaust r bad
    refine ⟨i,i.ok,fun j _ => ?_⟩
    rw [seen]
    change M.mem j.v r.v ↔ val M g (cp i j) ≠ 0
    rw [← h j]
    by_cases ne : M.mem j.v r.v
    · simp only [IU823FO.bit,ite_eq_left ne]
      exact iff_of_true ne nz
    · simp only [IU823FO.bit,ite_eq_right ne]
      exact iff_of_false ne (fun f => f rfl)

theorem full_tape_not_below (z : Real M) : Full (fun r => ¬ TLe r z) :=
  full_of_roster _ (IU863.roster_internal (bitIn z))
    (fun _ h => IU863.roster_hit (not_not.mp h))

theorem real_of_reads_pair {g : M.obj} {y : N M}
    (hg : ∀ j, val M g j = cp y j) {r s : Real M}
    (h : Reads g r s) : row r y = s := by
  apply Real.ext
  apply M.ext
  intro t
  by_cases ht : M.mem t M.omega
  · let j : N M := ⟨t,ht⟩
    have e := h j
    rw [hg] at e
    exact (row_spec r y j).trans e
  · exact iff_of_false (fun z => ht ((row r y).sub t z)) (fun z => ht (s.sub t z))

/-- For any prescribed sparse row, full-measure avoidance of the entire
lower cone of a fixed internal oracle holds on the original tape law. -/
theorem full_row_not_below (y : N M) (z : Real M) :
    Full (fun r => ¬ TLe (row r y) z) := by
  obtain ⟨g,e⟩ := code (M:=M) (f:=cp y) (by fd)
  have hg (j : N M) : val M g j = cp y j := congrFun e j
  have inj : Inject M g := by
    intro i j h
    rw [hg,hg] at h
    exact (cp_inj h).2
  exact transfer inj (fun _ _ h t => (real_of_reads_pair hg h).symm ▸ t)
    (full_tape_not_below z)

/-- Adding the block parameter cannot put a full-measure fresh draw
below any fixed internal oracle, since it still computes the raw row. -/
theorem full_joined_row_not_below (a z : Real M) (y : N M) :
    Full (fun r => ¬ TLe (join a (row r y)) z) :=
  (full_row_not_below y z).mono fun r h u => h ((join_r a (row r y)).trans u)

theorem full_sample_avoids_fixed_degree (A : ListCode M) (y : N M) (z : Real M) :
    Full (fun r => sample A r y ≠ degree z) :=
  (full_joined_row_not_below (A.baseAt (lo y)) z y).mono fun _ h e =>
    h (sameDegree e)

end IU225.FixedCone
