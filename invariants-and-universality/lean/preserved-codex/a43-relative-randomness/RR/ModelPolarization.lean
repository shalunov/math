import RR.ModelRepresentedExtraction
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}

theorem sum_sq (x y : N M) :
    square (plus x y) = plus (plus (square x) (square y)) (ev (times x y)) := by
  rw [square,add_times,times_add,times_add,times_comm y x,comm (times x y) (times y y),add_swap]
  rfl

theorem diff_order (l : x ≤ y) :
    plus (square (distance x y)) (ev (times x y)) = plus (square x) (square y) := by
  obtain ⟨z,rfl⟩ := apart l
  rw [distance,(IU823FO.cut_le _ _).mpr (leP _ _),Exit.cut_plus,zp,times_add,
    double_add,sum_sq x z,← add_assoc,← add_assoc,ev,comm (square z),add_assoc (times x x)]
  rfl

theorem diff_sq (x y : N M) :
    plus (square (distance x y)) (ev (times x y)) = plus (square x) (square y) := by
  rcases total x y with l|l
  · exact diff_order l
  rw [distance_symm,times_comm,comm (square x)]
  exact diff_order (.inr l)

theorem halves (x y : N M) : plus (square (plus x y)) (square (distance x y)) =
    ev (plus (square x) (square y)) := by
  rw [sum_sq,add_assoc,comm (ev _),diff_sq]
  rfl

theorem dist_bound (l : x ≤ plus y z) (r : y ≤ plus x z) : distance x y ≤ z := by
  rcases total x y with h|h
  · obtain ⟨w,rfl⟩ := apart h
    rw [distance,(IU823FO.cut_le _ _).mpr (leP _ _),Exit.cut_plus,zp]
    exact drop_add r
  obtain ⟨w,rfl⟩ := apart (.inr h)
  rw [distance_symm,distance,(IU823FO.cut_le _ _).mpr (leP _ _),Exit.cut_plus,zp]
  exact drop_add l

theorem sum_bound (x y : N M) : square (plus x y) ≤ ev (plus (square x) (square y)) := by
  rw [sum_sq]
  exact monoR _ (young _ _)

theorem half_bound (a b c d : N M) :
    square (distance (plus a c) (plus b d)) ≤
      ev (plus (square (distance a b)) (square (distance c d))) := by
  apply ll _ (sum_bound _ _)
  apply square_mono
  apply dist_bound
  · rw [add_swap]
    exact sum_mono (to_distance _ _) (to_distance _ _)
  rw [distance_symm a,distance_symm c,add_swap]
  exact sum_mono (to_distance _ _) (to_distance _ _)

end RR.Internal.Energy
