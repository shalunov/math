import IU1077AxisReadback
import IU1077GradedFork

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077
noncomputable section
open Cap Cap.Filling Graded

/-- A failure of the Kazhdan construction forces an obstruction at a
finite list of seed relations, on an explicitly bounded test set. -/
theorem finite_failure (h : ¬ KazhdanExists) :
    ∃ L : Stage, Listed L ∧ Reached L ∧ Eligible L ∧ Kazhdan L.Q ∧ ∃ n : ℕ,
      (∃ g : Seed, PowerStop L n g) ∨
      (∃ H : Subgroup Seed, ForceStop L n H ∧
        Infinite (H.map L.π) ∧ ¬ IsCyclic (H.map L.π)) := by
  rcases filling_alternative with fail|⟨N,hn,hi,hs,hq,hk,_⟩
  · obtain ⟨L,list,r,n,f⟩ := finite_stop fail
    refine ⟨L,list,r,r.ready,stage_property L,n,?_⟩
    rcases f with p|⟨H,t⟩
    · exact .inl p
    obtain ⟨_,_,hin,nc,_⟩ := forcing_domain r t
    exact .inr ⟨H,t,hin,nc⟩
  exact (h ⟨Seed ⧸ N,inferInstance,hi,hs,hq,hk⟩).elim

/-- This is a disjunction, not the printed corollary. Both unresolved
branches are retained with the groups that failed to be obtained.
The successful branch uses the same restricted wreath product for
both conclusions, with the original Borel structures. -/
theorem ascent_alternative :
    Printed ∨ (¬ KazhdanExists ∧ Stops) ∨
      (¬ MonsterExists ∧ ∀ P : Parameters, 3 ≤ P.d → 2 ≤ P.gaps → P.gaps < P.p.val →
        P.sphere_failure ∨ P.disk_failure ∨ P.long_pair) := by
  by_cases hk : KazhdanExists
  · by_cases hm : MonsterExists
    · obtain ⟨J,gj,p,hj,⟨m⟩⟩ := hm
      obtain ⟨D,gd,hi,hs,hq,hk⟩ := hk
      have := hj.infinite
      have := hj.simple
      have := hj.fg
      exact .inl ⟨Witness J D,inferInstance,properties J D hj.quasi hq hk m⟩
    refine .inr (.inr ⟨hm,?_⟩)
    intro P hd hg hp
    rcases P.graded_fork hd hg hp with s|d|l|⟨a,b⟩
    · exact .inl s
    · exact .inr (.inl d)
    · exact .inr (.inr l)
    exact (hm ⟨_,_,_,a,b⟩).elim
  obtain ⟨L,_,r,_,_,n,h⟩ := finite_failure hk
  refine .inr (.inl ⟨hk,L,r,n,?_⟩)
  rcases h with p|⟨H,t,_⟩
  · exact .inl p
  exact .inr ⟨H,t⟩

end
end IU1077
