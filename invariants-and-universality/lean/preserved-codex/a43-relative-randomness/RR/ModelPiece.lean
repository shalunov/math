import RR.ModelBoundary
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

/-- A single piece of a total relation can miss less than any prescribed
dyadic budget. If the open error were too large, truncate it before
using the game so that the new piece can be pasted disjointly. -/
theorem near_piece (ad : AD M) {R : M.obj} (t : Total M R) (k : N M) :
    ∃ U C : Real M, Thin (OpenAt U 0) k ∧ Piece R U C := by
  obtain ⟨G,g⟩ := best_pieces ad R
  let i := S (exponent (S k) 0)
  let U := entry M G i
  obtain ⟨C,c⟩ := (g i).1
  refine ⟨U,C,?_,c⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨m,E,e,q⟩ := truncate_open U (S k)
  obtain ⟨B,b⟩ := solo_open (P:=fun a => ¬stage U 0 m a)
    (fun v => (stageR _ _ _ v).neg) (stageL _ _ _).neg.overt
  have u : Large B (S k) := by
    apply (large_iff _ _).mpr
    intro h
    have z : Thin (OpenAt E (S k)) (S k) := ⟨E,e,fun _ => id⟩
    apply bad
    apply (h.either z).sub
    intro a v
    exact (q a v).imp (fun r s => (b a).mp s r) id
  obtain ⟨W,l,w,p⟩ := positive_piece ad t u
  have d (a) (v : ¬OpenAt W 0 a) : OpenAt U 0 a :=
    stage_open _ (not_not.mp fun h => p a v ((b a).mpr h))
  obtain ⟨H,v,r⟩ := shrink U 0 0 (openR W 0) (openO _ _)
  apply (large_iff _ _).mp l
  exact (approximate_thin (g i) (merge (g i).1 w d r) v).sub
    fun a h => ⟨d a h,fun m => h ((r a).mp m).2⟩

end RR.Internal
