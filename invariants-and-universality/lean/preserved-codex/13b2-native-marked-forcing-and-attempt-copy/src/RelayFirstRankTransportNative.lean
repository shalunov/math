import IU13BEmbImage
import RelayStageDescendingNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

def FirstRankRelative (M : ZFCModel.{0}) (X x a F : M.obj) :=
  (∃ A, M.mem A X ∧ Emb.Link M X F a A ∧ M.mem x A) ∧
  ¬ ∃ b, M.mem b X ∧ M.mem b a ∧
    ∃ B, M.mem B X ∧ Emb.Link M X F b B ∧ M.mem x B

theorem first_rank_relative_adm (M : ZFCModel.{0}) :
    Emb.Adm M (fun X q => FirstRankRelative M X (q 0) (q 1) (q 2)) := by
  unfold FirstRankRelative
  exact (((Emb.dMainLink M).and (Emb.member M 0 3)).some 3).and
    (((Emb.member M 4 1).and
      (((Emb.dLink M).and (Emb.member M 0 5)).some 5)).some 4).neg

theorem first_rank_relative_iff {X x a F : M.obj} (tr : M.isTrans X)
    (af : M.mem a X) (ff : M.mem F X) :
    FirstRankRelative M X x a F ↔
      (∃ A, M.atPair F a A ∧ M.mem x A) ∧
      ¬ ∃ b B, M.mem b a ∧ M.atPair F b B ∧ M.mem x B := by
  constructor
  · rintro ⟨⟨A,aw,lk,xx⟩,least⟩
    refine ⟨⟨A,(Emb.link_iff tr ff af aw).mp lk,xx⟩,?_⟩
    rintro ⟨b,B,ba,atb,xb⟩
    have bx := tr _ af _ ba
    have Bw := Emb.edge_mem tr ff atb
    exact least ⟨b,bx,ba,B,Bw,(Emb.link_iff tr ff bx Bw).mpr atb,xb⟩
  · rintro ⟨⟨A,atA,xa⟩,least⟩
    have ax := Emb.edge_mem tr ff atA
    refine ⟨⟨A,ax,(Emb.link_iff tr ff af ax).mpr atA,xa⟩,?_⟩
    rintro ⟨b,bw,ba,B,Bw,lk,xb⟩
    exact least ⟨b,B,ba,(Emb.link_iff tr ff bw Bw).mp lk,xb⟩

theorem elementary_transfers_first_rank {X N f x a H : M.obj}
    (elem : Elementary M X N f) (tr : M.isTrans X) (nt : M.isTrans N)
    (mx : M.mem x X) (ma : M.mem a X) (mh : M.mem H X) :
    ((∃ A, M.atPair H a A ∧ M.mem x A) ∧
      ¬ ∃ b B, M.mem b a ∧ M.atPair H b B ∧ M.mem x B) ↔
    ((∃ A, M.atPair (M.app f H) (M.app f a) A ∧ M.mem (M.app f x) A) ∧
      ¬ ∃ b B, M.mem b (M.app f a) ∧ M.atPair (M.app f H) b B ∧ M.mem (M.app f x) B) := by
  exact (first_rank_relative_iff tr ma mh).symm.trans
    ((elem.transfer3 (first_rank_relative_adm M) mx ma mh).trans
      (first_rank_relative_iff nt (elem.1.2 _ ma).1 (elem.1.2 _ mh).1))

end IU13B2.Dyadic.InternalTree.Loom
