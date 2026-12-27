import IU881PosteriorSlices
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

/-- A strict product witness uses one element of the increasing union,
so it already appears at a model-finite partial sum. -/
theorem posterior_total_product (ad : AD M) (n a : N M) (z : Real M) :
    CutMul M (prefixWeight d a z) (CountableCutSum M (posteriorRow d n a z)) =
      prefixWeight d a z := by
  have r : Maps M M.omega (NumberCuts M) (posteriorRow d n a z) := (posterior_row d ad n a z).1
  have v := (prefix_unit d ad a).r.cut z
  have e := (slice_values d ad n a z).2.2
  have t := countableCutSum_mem r
  apply numerical_cut_ext (cutMul_mem v t) v
  intro q
  constructor
  · intro h
    obtain ⟨u,w,b,c,l⟩ := (cutMul_has v t _).mp h
    obtain ⟨i,g⟩ := (countableCutSum_has _ _).mp c
    have p := (cutMul_has v (sumTo_mem r i) q).mpr ⟨u,w,b,g,l⟩
    rw [posterior_finite_product d ad n a z] at p
    rw [← e]
    exact (countableCutSum_has _ _).mpr ⟨i,p⟩
  intro h
  rw [← e] at h
  obtain ⟨i,g⟩ := (countableCutSum_has _ _).mp h
  rw [← posterior_finite_product d ad n a z] at g
  exact cut_left_scale_mono v (sumTo_mem r i) t
    (fun _ b => (countableCutSum_has _ _).mpr ⟨i,b⟩) _ g

theorem posterior_default_sum (ad : AD M) (n a : N M) (z : Real M)
    (h : prefixWeight d a z = M.empty) :
    CountableCutSum M (posteriorRow d n a z) = CutOne M := by
  let F := posteriorRow d n a z
  have r := posterior_row d ad n a z
  have m : Maps M M.omega (NumberCuts M) F := r.1
  have t (i : N M) : read M F i.v = defaultBit i := (r.2 i).trans (posterior_zero d ad n a i z h).2
  have e (i : N M) : SumTo M F (S i) = CutOne M := by
    apply D.ind (r:=fun j => SumTo M F (S j) = CutOne M) _ _ _ i
    · exact (vSumTo (V.const F) (Num.norm (V.root M)).s).eq (V.const _)
    · rw [sumTo_succ m,sumTo_zero m,t,defaultBit,ite_eq_left rfl,
        cutAdd_comm (numerical_zero M) (cutOne_mem M),cut_add_zero (cutOne_mem M)]
    intro j ih
    rw [sumTo_succ m,ih,t,defaultBit,ite_eq_right (sn j),cut_add_zero (cutOne_mem M)]
  change CountableCutSum M F = _
  apply M.ext
  intro x
  rw [countableCutSum_has]
  constructor
  · rintro ⟨i,y⟩
    rcases casesN i with rfl|⟨i,rfl⟩
    · rw [sumTo_zero m] at y
      exact (M.empty_spec _ y).elim
    rwa [e] at y
  intro y
  exact ⟨S 0,by rwa [e]⟩

/-- Cancellation is applied only on positive history cuts. Its reverse
application uses the unit bound just obtained in the first direction. -/
theorem posterior_normalized (ad : AD M) (n a : N M) (z : Real M) :
    CountableCutSum M (posteriorRow d n a z) = CutOne M := by
  by_cases h : prefixWeight d a z = M.empty
  · exact posterior_default_sum d ad n a z h
  have v := prefix_unit d ad a
  have c := v.r.cut z
  have b := v.b z
  have t : M.mem (CountableCutSum M (posteriorRow d n a z)) (NumberCuts M) :=
    countableCutSum_mem (posterior_row d ad n a z).1
  have eq := (posterior_total_product d ad n a z).trans (cut_mul_one c).symm
  have u := mass_cancel c h b t (cutOne_mem M) (subId _) (by rw [eq]; exact subId _)
  exact eqSub u (mass_cancel c h b (cutOne_mem M) t u (by rw [eq]; exact subId _))

theorem posterior_sup (ad : AD M) (n a : N M) (z : Real M) :
    CutSup M (NumberCuts M) (SumBank M (posteriorRow d n a z)) (CutOne M) := by
  have c : M.mem (CountableCutSum M (posteriorRow d n a z)) (NumberCuts M) :=
    countableCutSum_mem (posterior_row d ad n a z).1
  rw [← posterior_normalized d ad n a z]
  exact cutSup_of_union c

end IU881.Freeze
