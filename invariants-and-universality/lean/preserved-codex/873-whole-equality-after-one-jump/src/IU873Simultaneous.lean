import IU873JointEvent
/-! Both GL₁ identities on a single internal set of the original degree
vectors. Every representative is allowed, with no selector on degrees. -/
open IU16410 IU823FO IU881 IU873
noncomputable section
namespace IU873Whole
universe u
variable {M : Model.{u}} {I a H A : M.obj} {b : Real M}

/-- Intersect a vector event with both saturated low conditions. -/
def lowPart (A S H : M.obj) (b : Real M) :=
  IU881.cut M A fun v => M.mem (read M H v) (lowSet b) ∧
    ∃ j : Real M, IsJoint b S v j ∧ M.mem (degree j) (lowSet b)

theorem mem_lowPart (A S H : M.obj) (b : Real M) (v : M.obj) :
    M.mem v (lowPart A S H b) ↔ M.mem v A ∧ M.mem (read M H v) (lowSet b) ∧
      ∃ j : Real M, IsJoint b S v j ∧ M.mem (degree j) (lowSet b) := by
  apply mem_cut
  apply D.and (((V.const H).rd (V.root M)).mem (V.const _))
  apply D.exR
  let j := RV.view (V.last (base M))
  exact (isJointD b S (V.root M).up j).and ((V.degree j).mem (V.const _))

theorem low_readback {v S : M.obj} (p : M.mem v (lowPart A S H b))
    {j y : Real M} (t : IsJoint b S v j) (q : degree y = read M H v) :
    LowOver b j ∧ LowOver b y := by
  obtain ⟨_,hy,k,hk,lo⟩ := (mem_lowPart _ _ _ _ _).mp p
  obtain ⟨x,hx,lx⟩ := (low_mem _ _).mp lo
  obtain ⟨z,hz,lz⟩ := (low_mem _ _).mp hy
  exact ⟨low_respects (hx.symm.trans (joint_same hk t)) lx,
    low_respects (hz.symm.trans q.symm) lz⟩

/-- Restrict the same A on the original input product. The packed tape is
only used to prove fullness. It is absent from the definition of the set. -/
theorem lowPart_full (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (f : SupportFacts I a H) (l : Listing M (essentials I a H))
    (p : M.mem A (coins M I a)) :
    M.mem (lowPart A (essentials I a H) H b) (coins M I a) := by
  obtain ⟨sub,pa⟩ := (mem_coins _ _ _).mp p
  apply (mem_coins _ _ _).mpr
  refine ⟨fun v r => sub _ ((mem_lowPart _ _ _ _ v).mp r).1,?_⟩
  apply IU873.fair_mono (IU873.fair_both pa (joint_identification ad d h f l).2.2)
  intro z r
  obtain ⟨y,eq⟩ := (mem_degrees _).mp (output_mem (a:=a) h.1 z)
  exact (mem_lowPart _ _ _ _ _).mpr ⟨r.1,
    (low_mem _ _).mpr ⟨y,eq,(r.2.2 y eq.symm).1⟩,
    l.joint a b z,actual_joint d l b z,(low_mem _ _).mpr ⟨_,rfl,r.2.1⟩⟩

end IU873Whole
