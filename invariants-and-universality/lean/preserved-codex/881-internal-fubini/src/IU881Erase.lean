import IU881Omit
/-! Overwriting a coordinate twice.  A constant conditional law has
a genuine resampling invariance, including at the original tape. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


theorem by_rows (I a H : M.obj) {x y : Real M} (h : ∀ i, row M x i = row M y i) :
    value M I a H x = value M I a H y := by
  apply congrArg (read M H)
  apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
  intro j hj
  rw [vector_get _ _ hj,vector_get _ _ hj,h]

theorem overwrite (I a H : M.obj) (n : N M) (x y z : Real M) :
    value M I a H (splice n (splice n x y) z) = value M I a H (splice n x z) := by
  apply by_rows; intro i
  by_cases h : i = n
  · subst i; rw [splice_row,splice_row]
  rw [splice_other h,splice_other h,splice_other h]

theorem resampling (ad : AD M) (n : N M) {p : Real M → Prop}
    (d : IU821FO.Region M p) :
    (Fair M fun x => Fair M fun y => p (splice n x y)) ↔ Fair M p :=
  (fubini ad (p:=fun x y => p (splice n x y))
    (fun u v => d (spliceV n u v))).symm.trans (splice_law n p)

def erase (I a H : M.obj) (n : N M) :=
  Fair M fun x => Fair M fun y => value M I a H (splice n x y) = value M I a H x

theorem eraseD (I a H : M.obj) (n : N M) :
    binaryD (fun x y => value M I a H (splice n x y) = value M I a H x) :=
  fun u v => (outputD _ _ _ (spliceV n u v)).eq (outputD _ _ _ u)

theorem erase_row (ad : AD M) (ha : lists M I a)
    (h : ∀ i : N M, M.mem i.v I → masked I a H i) (n : N M) :
    erase I a H n := by
  by_cases hi : M.mem n.v I
  · apply (resampling ad n (p:=fun x => Fair M fun y =>
      value M I a H (splice n x y) = value M I a H x)
      (fun u => conditionalD (p:=fun x y => value M I a H (splice n x y) = value M I a H x) (eraseD I a H n) u)).mp
    apply (h n hi).mono
    rintro x ⟨t,e⟩
    apply e.mono; intro y hy
    apply e.mono; intro z hz
    rw [overwrite,← section_splice ha hi,← section_splice ha hi,hz,hy]
  apply (fair_true M).mono; intro x _
  apply (fair_true M).mono; intro y _
  unfold value
  apply congrArg (read M H)
  apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
  intro j hj
  have e : asN M j ≠ n := by
    intro u
    apply hi
    rw [← u,norm_index ha hj]; exact hj
  rw [vector_get _ _ hj,splice_other e,vector_get _ _ hj]

end IU881.Freeze
