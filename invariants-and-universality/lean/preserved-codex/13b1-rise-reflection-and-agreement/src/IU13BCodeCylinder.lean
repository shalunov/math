import IU13BCodeAlgebra

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem fail_digit (s : SigmaOn M (M.power M.omega) B)
    (code : ∀ U, M.mem U B ↔ Good M M.omega (M.power M.omega) U)
    (x : M.obj) (n : M.mem i M.omega) :
    ∃ U, M.mem U B ∧ ∀ y, M.mem y U ↔ real M y ∧ ¬(M.mem i x ↔ M.mem i y) := by
  obtain ⟨U,p,g⟩ := digit n (M.power M.omega)
  by_cases h : M.mem i x
  · obtain ⟨V,v,b⟩ := s.compl _ ((code _).mpr p)
    refine ⟨V,v,fun y => ?_⟩
    rw [b,g]
    exact and_congr_right fun k => not_congr ((and_iff_right k).trans
      ⟨fun z => iff_of_true h z,fun q => q.mp h⟩)
  refine ⟨U,(code _).mpr p,fun y => ?_⟩
  rw [g]
  exact and_congr_right fun _ => ⟨fun k q => h (q.mpr k),
    fun q => Classical.byContradiction fun z => q (iff_of_false h z)⟩

theorem basic (s : SigmaOn M (M.power M.omega) B)
    (code : ∀ U, M.mem U B ↔ Good M M.omega (M.power M.omega) U)
    (x : M.obj) (p : M.mem n M.omega) :
    ∃ U, M.mem U B ∧ ∀ y, M.mem y U ↔ real M y ∧ same M n x y := by
  obtain ⟨R,r⟩ := M.relate n B (push (M.power M.omega) (M.env x))
    (fun z => ∀ y, M.mem y (z 1) ↔ M.mem y (z 2) ∧ ¬(M.mem (z 0) (z 3) ↔ M.mem (z 0) y))
    (by int16410)
  change M.Rel n B R (fun i U => ∀ y, M.mem y U ↔ real M y ∧ ¬(M.mem i x ↔ M.mem i y)) at r
  obtain ⟨D,d,w⟩ := small_image r (sub_bound (M.omega_ord.1 _ p))
    (fun _ _ _ _ _ _ a b => M.laws.ext _ _ fun y => (a y).trans (b y).symm)
  obtain ⟨A,u,t⟩ := Line.Dyad.count_union s d (fun _ i => ((w _).mp i).1)
  obtain ⟨U,g,l⟩ := s.compl _ u
  refine ⟨U,g,fun y => ?_⟩
  rw [l,t]
  apply and_congr_right
  intro a
  constructor
  · intro j i m
    obtain ⟨V,h,b⟩ := fail_digit s code x (M.omega_ord.1 _ p _ m)
    exact Classical.byContradiction fun e => j ⟨_,(w _).mpr ⟨h,i,m,b⟩,(b _).mpr ⟨a,e⟩⟩
  rintro e ⟨V,h,b⟩
  obtain ⟨_,i,m,k⟩ := (w _).mp h
  exact ((k _).mp b).2 (e i m)

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
