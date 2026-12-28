import IU13BNativeMSWeakGlobalTrace
import IU13BNativeMSGlobalTestGrid

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem same_bit_prefix_keys_for_compatible {m n a a' u u' : M.obj}
    (sub : M.sub m n) (s : same M n a' a)
    (p : ExactBitPrefix M m a u) (p' : ExactBitPrefix M m a' u') : u = u' := by
  exact M.laws.ext _ _ (fun b => (p b).trans ((and_congr_right (fun bm =>
    (s _ (sub _ bm)).symm)).trans (p' b).symm))

theorem all_ancestor_global_tests_apply {I D F C A V C₀ W H n j z a : M.obj}
    (hm : M.Map H M.omega M.omega)
    (fm : M.Map F I V)
    (fread : ∀ t, M.mem t I → M.Map (M.app F t) M.omega A)
    (words : ∀ z a k, M.mem (M.ordered z a) I → M.mem k M.omega →
      ∃ u, ExactBitPrefix M (M.app H k) a u ∧ M.app (M.app F (M.ordered z a)) k = M.ordered k u)
    (cm : M.Map C M.omega C₀)
    (dMap : ∀ t d, M.mem t I → M.atPair D t d → M.Map d M.omega W)
    (jw : M.mem j M.omega) (windows : AllEarlierWindows M H j n)
    (global : ∀ k, M.mem k j ∨ k = j →
      ∃ u, ExactBitPrefix M (M.app H k) a u ∧
        GlobalTestMeet M F D I M.omega (M.ordered k u) (M.app C k))
    {g : M.obj}
    (here : ∀ k, M.mem k (M.succ j) → TowerSubTest M C k g) :
    GlobalEarlierCandidateTests M I D M.omega z a j n g := by
  intro z' a' d t e ti _ sameA td k kj
  subst t
  have kw : M.mem k M.omega := kj.elim
    (fun h => M.omega_ord.1 _ jw _ h) (fun e => e.symm ▸ jw)
  obtain ⟨u',uExact',stage⟩ := words _ _ _ ti kw
  obtain ⟨u,uExact,meet⟩ := global _ kj
  obtain ⟨m,hm',mn⟩ := windows _ kj
  have sub : M.sub (M.app H k) n := (map_at hm hm').symm ▸ mn
  have eq := same_bit_prefix_keys_for_compatible sub sameA uExact uExact'
  have occurrence : OccursAt M F (M.ordered z' a') k (M.ordered k u) :=
    ⟨_,(fm.2 _ ti).2,((congrArg (M.ordered k) eq).trans stage.symm).symm ▸ ((fread _ ti).2 _ kw).2⟩
  obtain ⟨X,b,cx,bX,bg⟩ := here _ ((M.mem_succ _ _).mpr kj)
  have ad := ((dMap _ _ ti td).2 _ kw).2
  exact ⟨_,b,ad,meet _ _ _ _ ti kw occurrence td ad b ((map_at cm cx).symm ▸ bX),bg⟩

end IU13B1.NativeProjection
