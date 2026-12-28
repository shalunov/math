import IU13BCodeCollect

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem nor (s : M.AtMost D M.omega) (g : ∀ U, M.mem U D → Good M M.omega X U) :
    ∃ W, Good M M.omega X W ∧ ∀ x, M.mem x W ↔ M.mem x X ∧ ¬∃ U, M.mem U D ∧ M.mem x U := by
  obtain ⟨H,t,k⟩ := gather s g
  obtain ⟨a,h⟩ := M.cut H (push M.omega (push D (M.env X)))
    (fun z => z 0 = z 1 ∨ ∃ U, M.mem U (z 2) ∧ Val M (z 1) (z 3) (z 0) U)
    (by apply ZFCModel.D.either; · int16410
        apply ZFCModel.D.some; apply ZFCModel.D.both; · int16410
        apply dVal)
  change ∀ b, M.mem b a ↔ M.mem b H ∧ (b = M.omega ∨
      ∃ U, M.mem U D ∧ Val M M.omega X b U) at h
  have m := (h _).mpr ⟨t.2.2,.inl rfl⟩
  have no : ¬M.mem a M.omega := fun l => not_self M _ (M.omega_ord.1 _ l _ m)
  have neq : ¬a = M.omega := fun l => not_self M _ (l ▸ m)
  obtain ⟨T,w,_,j⟩ := kit_add t (a := a) (fun _ l => ((h _).mp l).1)
  obtain ⟨W,v⟩ := total M.omega X a
  refine ⟨W,⟨T,w,a,j,neq,v⟩,?_⟩
  intro x
  by_cases l : M.mem x X
  · rw [node v no l,and_iff_right l]
    apply not_congr
    constructor
    · rintro ⟨b,V,i,n,p,q⟩
      obtain ⟨U,r,u⟩ := ((h b).mp i).2.resolve_left n
      exact ⟨U,r,unique p u ▸ q⟩
    rintro ⟨U,r,u⟩
    obtain ⟨_,b,i,n,p⟩ := k U r
    exact ⟨b,U,(h _).mpr ⟨i,.inr ⟨_,r,p⟩⟩,n,p,u⟩
  exact iff_of_false (fun i => l (smaller v _ i)) (fun i => l i.1)

theorem inverse (g : Good M M.omega X U) :
    ∃ W, Good M M.omega X W ∧ ∀ x, M.mem x W ↔ M.mem x X ∧ ¬M.mem x U := by
  obtain ⟨W,w,d⟩ := nor (small_pair (M := M) U U)
    (X := X) (fun _ i => (((M.laws.pair_spec _ _ _).mp i).elim id id).symm ▸ g)
  refine ⟨W,w,?_⟩
  intro x
  rw [d]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨V,i,k⟩
    exact (((M.laws.pair_spec _ _ _).mp i).elim id id) ▸ k
  exact fun k => ⟨U,(M.laws.pair_spec _ _ _).mpr (.inl rfl),k⟩

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
