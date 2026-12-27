import CrossMeets
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P : IU11121.Forcing.Order M.toSets} (A : Presentation P) {G : Set M.obj}

theorem meets_generic (m : Meets M A.carrier A.edges G) : Generic P G := by
  refine ⟨m.inhabited,fun _ h => (A.valid _).mp (m.inside _ h),?_,?_,ground_decisions A m,?_,?_⟩
  · exact fun _ h _ k => m.weak _ _ h ((A.valid _).mpr k.2.1) ((A.edge _ _).mpr k)
  · intro p hp q hq
    obtain ⟨r,hr,l,k⟩ := m.directed _ _ hp hq
    exact ⟨_,hr,(A.edge _ _).mp l,(A.edge _ _).mp k⟩
  · intro s φ
    obtain ⟨D,b⟩ := M.cut A.carrier (push A.edges s) _
      (dInterpret M φ 1 0 (fun i => i+2))
    exact decide_graph A m _ D (fun p hp => (b p).trans
      ((and_iff_right hp).trans (interpret_iff A φ s ((A.valid p).mp hp))))
  · intro s φ
    have defn : M.D (fun e => ∃ x, ∀ q, M.atPair (e 1) q (e 0) →
        ¬ Interpret M (e 1) (push x (fun i => e (i+2))) φ q) := by
      apply D.some
      apply D.every
      apply D.imp (D.atPair M 3 0 2)
      apply D.imp _ (show M.D (fun _ => False) from ⟨.bot,fun _ => Iff.rfl⟩)
      apply (dInterpret M φ 3 0 (fun | 0 => 1 | i+1 => i+4)).congr
      intro e
      have eq : (fun i => e ((fun | 0 => 1 | i+1 => i+4) i)) =
          push (e 1) (fun i => e (i+4)) := by
        funext i
        cases i <;> rfl
      rw [eq]
    obtain ⟨D,b⟩ := M.cut A.carrier (push A.edges s) _ defn
    apply decide_graph A m _ D
    intro p hp
    rw [b,and_iff_right hp]
    apply exists_congr
    intro x
    constructor
    · exact fun k q l f => k q ((A.edge _ _).mpr l)
        ((interpret_iff A φ (push x s) l.1).mpr f)
    · exact fun k q l f => k q ((A.edge _ _).mp l)
        ((interpret_iff A φ (push x s) ((A.edge _ _).mp l).1).mp f)

end IU13B2.Dyadic.Cross
