import IU221MachineSyntax
open IU16410 IU823FO IU821FO IU821FO.Uniform IU222FO IU221FO
noncomputable section
namespace IU221FO.Syntax
universe u
open Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500
variable {f g h l w : ∀ M : Model.{u}, E M → M.obj}
variable {i j : ∀ M : Model.{u}, E M → N M}
variable {x y : ∀ M : Model.{u}, E M → Real M}

theorem closed (a : R x) (b : T w) :
    U fun M s => Closed (bit (x M s)) (w M s) := by
  simp only [Closed,allInside]
  apply U.all
  apply U.imp (U.graph (T.at 0) (T.at 0))
  apply U.imp (instruction a.up (T.at 0) b.up)
  unfold Table; unif
  exact b.up.up

theorem leCode (a : R x) (b : R y) :
    U fun M s => TLe (x M s) (y M s) := by
  unfold TLe Computes
  apply U.and
  · unfold Inside Graph; unif
    exact a.up.up.up
  · apply U.all
    apply U.imp (closed b.up (T.at 0))
    unfold Table Graph; unif
    exact a.up.up.up.up

theorem degCode (a : R x) :
    T fun M s => degree (x M s) := by
  apply T.pick (r:=fun M s => Degree (x M s)) T.empty
  unfold Degree
  repeat' first | with_reducible apply leCode | unif1
  all_goals exact a.up.up.up

theorem joinCode (a : R x) (b : R y) :
    R fun M s => join (x M s) (y M s) := by
  apply T.spec (r:=fun M s z => M.sub z M.omega ∧ Join (x M s) (y M s) (view M z))
  · unfold Join; unif
    all_goals first | exact a.up.up | exact b.up.up
  · intro M s z
    constructor
    · rintro ⟨h,e⟩
      let t : Real M := ⟨z,h⟩
      have d : Join (x M s) (y M s) t := by rw [← view_eq t]; exact e
      apply congrArg Real.v (show t = join (x M s) (y M s) from ?_)
      apply Real.by_bit
      intro i
      rcases parity i with ⟨j,rfl|rfl⟩
      · exact (d j).1.trans ((join_spec _ _ j).1.symm)
      · exact (d j).2.trans ((join_spec _ _ j).2.symm)
    · rintro rfl; exact ⟨Real.sub _,by rw [view_eq]; exact join_spec _ _⟩

theorem stripeCode (a : R x) (b : B i) :
    R fun M s => stripe (x M s) (i M s) := by
  apply T.pick (r:=fun M s => Represents (fun j => bit (x M s) (cp (i M s) j))) T.empty
  simp only [Represents,ne_eq]; unif
  all_goals first | exact a.up.up | exact b.up.up
end IU221FO.Syntax
