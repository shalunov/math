import IU873FreezeClient

/-! The single internal full event can also carry the literal factorization
and the all-row incidence criterion. No degree selector is used. -/
open IU16410 IU823FO IU881 IU873 IU873Support
open IU881.Freeze (failureCode)
open IU873.Machine (jump)
noncomputable section
namespace IU873Client
universe u
variable {M : Model.{u}} {I a H : M.obj} {b : Real M}

/-- On every vector of the original event, use any representative of the
least upper bound and any representative of the observed degree. -/
theorem every_representative {v : M.obj} (e : M.mem v (fullEvent I a H b))
    {j y : Real M} (joint : IsJoint b (essentials I a H) v j)
    (out : degree y = read M H v) :
    TLe j y ∧ TLe y (jump j) ∧ degree (jump y) = degree (jump j) := by
  obtain ⟨k,z,t,u,w⟩ := ((event_mem I a H b v).mp e).2
  exact three_respects (joint_same t joint) (u.trans out.symm) w

/-- This is one set of vectors, with the same I, a, H, b, essential set,
factor and joint throughout. It also fixes the computation status of all
rows, including those outside the essential set. -/
theorem common_jump_event (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (exclude : ¬failureCode M) :
    FiniteNonempty (M:=M) (essentials I a H) ∧
    ∃ (l : Listing M (essentials I a H)) (K D : M.obj),
      l.Factors I a H K ∧ M.mem D (coins M I a) ∧ M.sub D (fullEvent I a H b) ∧
      Determines I a H D ∧ ∀ v, M.mem v D →
        read M H v = read M K (l.restrictVec v) ∧
        (∀ i : N M, M.mem i.v I → (ComputesRow H i v ↔ M.mem i.v (essentials I a H))) ∧
        (∃ j y : Real M, IsJoint b (essentials I a H) v j ∧ degree y = read M H v) ∧
        ∀ j y : Real M, IsJoint b (essentials I a H) v j → degree y = read M H v →
          TLe j y ∧ TLe y (jump j) ∧ degree (jump y) = degree (jump j) := by
  have full : M.mem (fullEvent I a H b) (coins M I a) :=
    Classical.byContradiction fun miss => exclude (code_of_missing_event ad d h miss).2
  have eq := (support_iff ad d h).mp ((event_iff_support ad d h).mp full)
  obtain ⟨size,_,l,K,A,f,pa,det,agree⟩ := finite_support ad d h
  let D := IU881.cut M A fun v => M.mem v (fullEvent I a H b)
  have mem (v) : M.mem v D ↔ M.mem v A ∧ M.mem v (fullEvent I a H b) :=
    mem_cut _ ((V.root M).mem (V.const _)) _
  have pd : M.mem D (coins M I a) := (coins_ultra ad I a).2.2.2.2.1 A _ pa full
  refine ⟨size,l,K,D,f,pd,fun v r => ((mem v).mp r).2,
    fun v w r s => det v w ((mem v).mp r).1 ((mem w).mp s).1,?_⟩
  intro v r
  obtain ⟨va,ve⟩ := (mem v).mp r
  obtain ⟨factor,rows⟩ := agree v va
  obtain ⟨j,y,t,u,_⟩ := ((event_mem I a H b v).mp ve).2
  rw [eq] at rows
  exact ⟨factor,rows,⟨j,y,t,u⟩,fun _ _ g p => every_representative ve g p⟩

end IU873Client
