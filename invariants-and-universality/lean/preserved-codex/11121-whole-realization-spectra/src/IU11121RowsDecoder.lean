import IU11121RowsRankCell
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization IU11122
def ReadsHigh (V : ZFCModel.{0}) (Q x l n t : V.obj) :=
  ∃ q, V.mem q Q ∧ ∃ r, V.mem r Q ∧ V.mem q t ∧ ¬ V.mem r t ∧
    ∀ z u, V.mem z x → V.atPair l z u → V.mem q u → ¬ V.mem r u → V.atPair z n V.one

theorem obs_high (bi : BorelI V.toSets i B) (en : Enumerated V Q) (x l n : V.obj) :
    Observed V i B (ReadsHigh V Q x l n) := by
  let rel : GroundRelation V := fun s q t => ∃ r, V.mem r (s 0) ∧ V.mem q t ∧ ¬ V.mem r t ∧
    ∀ z u, V.mem z (s 1) → V.atPair (s 2) z u → V.mem q u → ¬ V.mem r u → V.atPair z (s 3) (s 4)
  have dr : InternallyCodedRelation V rel := by
    intro idx q t
    unfold rel
    sets16410
  apply obs_some bi.2.1 en dr (push Q (push x (push l (push n (V.env V.one)))))
  intro q _
  let inner : GroundRelation V := fun s r t => V.mem (s 0) t ∧ ¬ V.mem r t ∧
    ∀ z u, V.mem z (s 1) → V.atPair (s 2) z u → V.mem (s 0) u → ¬ V.mem r u → V.atPair z (s 3) (s 4)
  have di : InternallyCodedRelation V inner := by
    intro idx r t
    unfold inner
    sets16410
  apply obs_some bi.2.1 en di (push q (push x (push l (push n (V.env V.one)))))
  intro r _
  have ray := interval_rays bi
  exact obs_and bi.2.1 (obs_ray ray q) (obs_and bi.2.1 (obs_not bi.2.1 (obs_ray ray r))
    (obs_const bi.2.1 _))

theorem high_iff (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (rq : ∀ q, V.mem q Q ↔ PosRat V.toSets q) (ha : Recurrent V a) (hn : V.mem n V.omega) :
    ReadsHigh V Q x l n (V.app l a) ↔ V.atPair a n V.one := by
  have ma := (P.alg.1 _).mpr ha.1
  obtain ⟨_,ml⟩ := rank.1
  constructor
  · rintro ⟨q,_,r,_,hq,hr,w⟩
    exact w a _ ma (ml.2 _ ma).2 hq hr
  intro h
  obtain ⟨q,r,pq,pr,hq,hr,same⟩ := bit_near P rank ha hn
  refine ⟨q,(rq q).mpr pq,r,(rq r).mpr pr,hq,hr,?_⟩
  intro z u mz atz qz rz
  rw [← map_at ml atz] at qz rz
  exact (same _ mz qz rz _).mp h

end
end IU11121.Spectra.FreshRows
