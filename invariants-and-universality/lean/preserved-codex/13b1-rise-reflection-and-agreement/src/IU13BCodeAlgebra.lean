import IU13BCodeNegate

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem algebra (X : M.obj) : ∃ B, SigmaOn M X B ∧
    ∀ U, M.mem U B ↔ Good M M.omega X U := by
  obtain ⟨B,l⟩ := M.cut (M.power X) (push M.omega (M.env X))
    (fun s => ∃ T, Ticket M (s 1) (s 2) (s 0) T) (by apply ZFCModel.D.some; apply dTicket)
  have d (U) : M.mem U B ↔ Good M M.omega X U :=
    (l _).trans (and_iff_right_of_imp (fun h => (M.laws.power_spec _ _).mpr (good_sub h)))
  refine ⟨B,⟨fun _ m => good_sub ((d _).mp m),?_,?_,?_⟩,d⟩
  · obtain ⟨W,w,k⟩ := nor (X := X) (D := M.empty)
      (small_one (x := X) fun _ e => (M.laws.empty_spec _ e).elim)
      (fun _ e => (M.laws.empty_spec _ e).elim)
    have eq : W = X := M.laws.ext _ _ fun x =>
      (k _).trans (and_iff_left fun ⟨_,m,_⟩ => M.laws.empty_spec _ m)
    exact eq ▸ (d _).mpr w
  · intro U m
    obtain ⟨W,w,k⟩ := inverse ((d _).mp m)
    exact ⟨_,(d _).mpr w,k⟩
  intro f m
  obtain ⟨R,r⟩ := M.relate M.omega B (M.env f)
    (fun z => M.atPair (z 2) (z 0) (z 1)) (by int16410)
  change M.Rel M.omega B R (M.atPair f) at r
  obtain ⟨D,c,v⟩ := small_image r (M.refl_bound _)
    (fun _ _ _ _ _ _ j k => (map_at m j).symm.trans (map_at m k))
  obtain ⟨W,w,k⟩ := nor c (fun _ h => (d _).mp ((v _).mp h).1)
  obtain ⟨U,u,a⟩ := inverse w
  refine ⟨_,(d _).mpr u,?_⟩
  intro x
  rw [a,k]
  constructor
  · rintro ⟨b,n⟩
    obtain ⟨V,j,p⟩ := Classical.byContradiction (fun z => n ⟨b,z⟩)
    obtain ⟨_,i,g,t⟩ := (v _).mp j
    exact ⟨_,g,(map_at m t).symm ▸ p⟩
  rintro ⟨i,g,h⟩
  obtain ⟨b,t⟩ := m.2 i g
  exact ⟨good_sub ((d _).mp b) _ h,fun z => z.2 ⟨_,(v _).mpr ⟨b,i,g,t⟩,h⟩⟩

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
