import RelayFirstRankTransportNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

def FirstLevel (M : ZFCModel.{0}) (H x a : M.obj) :=
  M.mem x (M.app H a) ∧ ∀ b, M.mem b a → ¬ M.mem x (M.app H b)

theorem actual_first_level_arrow {X N f x a F H δ θ : M.obj}
    (el : Elementary M X N f) (tx : M.isTrans X) (tn : M.isTrans N)
    (xx : M.mem x X) (ax : M.mem a X) (fx : M.mem F X) (dx : M.mem δ X)
    (o : M.Ordinal θ) (hh : levels M θ H) (ff : levels M δ F)
    (dt : M.mem δ θ) (ad : M.mem a δ) (jt : M.mem (M.app f a) θ)
    (cover : M.sub (M.app H (M.app f a)) N)
    (r : FirstLevel M H x a) :
    FirstLevel M H (M.app f x) (M.app f a) := by
  have aa : M.mem a (M.succ δ) := below_top ad
  obtain ⟨B,fmap⟩ := ff.1
  have first : (∃ A, M.atPair F a A ∧ M.mem x A) ∧
      ¬ ∃ b C, M.mem b a ∧ M.atPair F b C ∧ M.mem x C := by
    refine ⟨⟨_,(fmap.2 _ aa).2,?_⟩,?_⟩
    · simpa only [← hh.agree ff o (below_top dt) aa] using r.1
    · rintro ⟨b,C,ba,fb,xb⟩
      have bd := (ord_mem o dt).1 _ ad _ ba
      rw [← map_at fmap fb,← hh.agree ff o (below_top dt) (below_top bd)] at xb
      exact r.2 _ ba xb
  have target := (elementary_transfers_first_rank el tx tn xx ax fx).mp first
  have od := ord_mem o dt
  have img := Emb.transfer_levels el tx tn dx fx ff od
  have md := (el.mem_iff ax dx).mpr ad
  have io := el.map_ordinal tn dx od
  have within : M.sub (M.succ (M.app f a)) (M.app f δ) := by
    intro i hi
    rcases (M.mem_succ _ _).mp hi with qi|rfl
    · exact io.1 _ md _ qi
    · exact md
  have agree {i A : M.obj} (ii : M.mem i (M.succ (M.app f a))) :
      M.atPair (M.app f F) i A ↔ A = M.app H i :=
    img.agree tn (el.1.2 _ fx).1 o hh jt within cover ii
  obtain ⟨A,atA,ra⟩ := target.1
  refine ⟨(agree (at_top _ _)).mp atA ▸ ra,?_⟩
  intro b ba xb
  exact target.2 ⟨b,_,ba,(agree (below_top ba)).mpr rfl,xb⟩

end IU13B2.Dyadic.InternalTree.Loom
