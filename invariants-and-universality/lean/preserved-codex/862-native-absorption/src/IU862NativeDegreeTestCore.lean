import IU862NativeCreditJointFinish

/-! Finite stopping of the exact raw compact-prefix recursion and
countable null covers for the actual outer product. These do not use
dependent choice on reals or arbitrary-event Fubini. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7200

theorem finite_good_word (H x : M.obj) (base0 : GoodWord M H 0 M.empty 0) (n : N M) :
    (∀ j, j < n → ExtendsGood M H j (Restrict M (S j).v x)) →
    ∃ w, GoodWord M H n (Restrict M n.v x) w := by
  apply D.ind (r:=fun n => (∀ j, j < n → ExtendsGood M H j (Restrict M (S j).v x)) →
    ∃ w, GoodWord M H n (Restrict M n.v x) w) _ _ _ n
  · apply D.imp
    · apply D.allN
      let j := Num.norm (V.last (base M))
      let n := (Num.norm (V.root M)).up
      exact (j.lt n).imp (dExtendsGood H j (vRestrict j.s.v (V.const x)))
    · apply D.exN
      let n := (Num.norm (V.root M)).up
      exact dGoodWord H n (vRestrict n.v (V.const x)) (Num.norm (V.last (base M)))
  · intro _
    rw [restrict_zero]
    exact ⟨0,base0⟩
  · intro j ih a
    obtain ⟨w,d⟩ := ih (fun i h => a i (ltS.mpr (.inr h)))
    have z := a j (next j) w
    rw [restrict_restrict _ (nat_sub_of_le (.inr (next j)))] at z
    obtain ⟨u,_,e⟩ := z d
    exact ⟨u,e⟩

theorem raw_finite_witness (ad : AD M) {Pos K x : M.obj} (n : N M)
    (hx : M.mem x (Arrays M n.v)) (root : M.mem M.empty (read M Pos (0 : N M).v))
    (actual : PrefixWitnessesIn M Pos K)
    (steps : ∀ j : N M, j < n → RawExtends M Pos j (Restrict M (S j).v x)) :
    ∃ t, M.mem t K ∧ Maps M M.omega (IU882.C M) t ∧ RepresentsRows M n.v x (Restrict M n.v t) := by
  obtain ⟨R,hR⟩ := representative_bank_of_ad ad (nat_sub_omega n) ((arrays_spec _ _).mp hx)
  let H := LocalCode M Pos R
  have emp : M.sub (0 : N M).v n.v := fun i a => (M.empty_spec i a).elim
  have b0 : GoodWord M H 0 M.empty 0 := by
    have h := (good_word_iff_raw (Pos:=Pos) (n:=(0 : N M)) (w:=(0 : N M)) hR emp (array_restrict_mem emp hx))
    rw [restrict_zero] at h
    apply h.mpr
    refine ⟨lo_zero,?_,?_⟩
    · have e := decode_has_representatives (w:=(0 : N M)) hR emp
      rwa [restrict_zero] at e
    · rwa [decode_zero]
  obtain ⟨w,g⟩ := finite_good_word H x b0 n
    (fun j h => (extends_word_iff_raw hR hx (nat_sub_of_le (Sle.mpr h))).mpr (steps j h))
  have raw := (good_word_iff_raw hR (fun _ a => a) (array_restrict_mem (fun _ a => a) hx)).mp g
  obtain ⟨t,T,mt,eq⟩ := actual n _ raw.2.2
  have e := raw.2.1
  rw [restrict_self_maps ((arrays_spec _ _).mp hx)] at e
  exact ⟨t,T,mt,eq.symm ▸ e⟩

theorem outer_null_is_caratheodory {v A : M.obj} (s : M.sub A (IU882.C M))
    (z : OuterCandidate M v A = M.empty) :
    Caratheodory M (OuterLaw M v) A := by
  refine ⟨s,?_⟩
  intro E e
  have x := outer_candidate_mono (fun i h => ((tapeMeet_spec _ _ i).mp h).2) (v:=v) (E:=TapeMeet M E A) (F:=A)
  have y : OuterCandidate M v (TapeMeet M E A) = M.empty :=
    M.ext _ _ (fun i => ⟨fun h => z ▸ x i h,fun h => (M.empty_spec i h).elim⟩)
  rw [outerLaw_read v e,outerLaw_read v (tapeMeet_sub e),outerLaw_read v (tapeDiff_sub e),y,
    cutAdd_comm (numerical_zero M) (outer_candidate_mem _ _),cut_add_zero (outer_candidate_mem _ _)]
  exact outer_candidate_mono (fun i h => ((clopenDiff_spec _ _ i).mp h).1)

theorem outer_null_either_caratheodory {v A : M.obj} (s : M.sub A (IU882.C M))
    (z : OuterCandidate M v A = M.empty ∨
      OuterCandidate M v (ClopenDiff M (IU882.C M) A) = M.empty) :
    Caratheodory M (OuterLaw M v) A := by
  rcases z with l|r
  · exact outer_null_is_caratheodory s l
  · have u := carath_complement (outer_null_is_caratheodory (tapeDiff_sub (fun _ a => a)) r)
    have eq : ClopenDiff M (IU882.C M) (ClopenDiff M (IU882.C M) A) = A := by
      apply M.ext
      intro x
      simp only [clopenDiff_spec]
      exact ⟨fun ⟨a,b⟩ => Classical.byContradiction (fun z => b ⟨a,z⟩),
        fun h => ⟨s x h,fun n => n.2 h⟩⟩
    rwa [eq] at u

theorem countableCutSum_empty {G : M.obj} (map : Maps M M.omega (NumberCuts M) G)
    (h : ∀ n : N M, read M G n.v = M.empty) : CountableCutSum M G = M.empty := by
  have all (n : N M) : SumTo M G n = M.empty := by
    apply D.ind (r:=fun j => SumTo M G j = M.empty) _ _ _ n
    · exact (vSumTo (V.const G) (Num.norm (V.root M))).eq (V.const _)
    · exact sumTo_zero map
    · intro j ih
      rw [sumTo_succ map,ih,h j,cut_add_zero (numerical_zero M)]
  apply M.ext
  intro z
  rw [countableCutSum_has]
  exact ⟨fun ⟨i,k⟩ => by rwa [all i] at k,fun k => (M.empty_spec z k).elim⟩

theorem outer_null_roster (ad : AD M) {v E G : M.obj}
    (content : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (s : M.sub E (IU882.C M)) (g : Maps M M.omega (M.power (IU882.C M)) G)
    (cover : ∀ x, M.mem x E → ∃ i : N M, M.mem x (read M G i.v))
    (null : ∀ i : N M, OuterCandidate M v (read M G i.v) = M.empty) :
    OuterCandidate M v E = M.empty := by
  have h := numerical_outer_countable_subadd ad content s g cover
  rw [countableCutSum_empty (outerMassBank_maps v G) (fun i => (outerMassBank_read v G i).trans (null i))] at h
  exact M.ext _ _ (fun i => ⟨h i,fun k => (M.empty_spec i k).elim⟩)

end IU862.Native.Arithmetic
end
