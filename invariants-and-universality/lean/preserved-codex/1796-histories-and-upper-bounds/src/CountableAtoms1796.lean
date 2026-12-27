import SemanticHull1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V B x Q d : M.obj}

def Counted (M : ZFCModel.{0}) (V B : M.obj) := M.sub B (M.power V) ∧ M.AtMost B M.omega

theorem Counted.add (h : Counted M V B) (s : M.sub x V) :
    ∃ D, Counted M V D ∧ M.sub B D ∧ M.mem x D := by
  obtain ⟨D,c⟩ := M.cut (M.power V) (push B (M.env x))
    (fun a => M.mem (a 0) (a 1) ∨ a 0 = a 2) (by sets16410)
  change ∀ z, M.mem z D ↔ M.mem z (M.power V) ∧ (M.mem z B ∨ z = x) at c
  refine ⟨D,⟨fun _ e => ((c _).mp e).1,?_⟩,fun _ e => (c _).mpr ⟨h.1 _ e,.inl e⟩,
    (c _).mpr ⟨(M.laws.power_spec _ _).mpr s,.inr rfl⟩⟩
  obtain ⟨f,m,j⟩ := h.2
  obtain ⟨T,t⟩ := M.relate D M.omega (push x (push M.empty (M.env f)))
    (fun a => (a 0 = a 2 ∧ a 1 = a 3) ∨ ∃ i, M.atPair (a 4) (a 0) i ∧ a 1 = M.succ i)
    (by sets16410)
  change M.Rel D M.omega T (fun z v => (z = x ∧ v = M.empty) ∨
    ∃ i, M.atPair f z i ∧ v = M.succ i) at t
  apply disjoint_codes t
  · intro z hz
    rcases ((c _).mp hz).2 with b|rfl
    · exact ⟨_,M.laws.infinity.1.2 _ (m.2 _ b).1,.inr ⟨_,(m.2 _ b).2,rfl⟩⟩
    · exact ⟨_,M.laws.infinity.1.1,.inl ⟨rfl,rfl⟩⟩
  · rintro z w v _ _ _ (⟨e,rfl⟩|⟨i,p,rfl⟩) (⟨l,r⟩|⟨b,q,r⟩)
    · exact e.trans l.symm
    · exact (M.succ_ne _ r.symm).elim
    · exact (M.succ_ne _ r).elim
    · obtain rfl := M.succ_inj (pair_domain m p).2 (pair_domain m q).2 r
      exact j _ _ (pair_domain m p).1 (pair_domain m q).1 ((map_at m p).trans (map_at m q).symm)

def SectionOf (M : ZFCModel.{0}) (V d i j u C : M.obj) :=
  ∀ x, M.mem x C ↔ M.mem x V ∧ ∃ a b, M.atPair x i a ∧ M.atPair x j b ∧ Test M d a b u

theorem ball_atoms (M : ZFCModel.{0}) (V d Q : M.obj) (count : M.AtMost Q M.omega) :
    ∃ B, Counted M V B ∧ ∀ u, M.mem u Q → ∃ C, M.mem C B ∧
      SectionOf M V d M.empty M.one u C := by
  obtain ⟨B,c⟩ := M.cut (M.power V)
    (push Q (push V (push d (push M.empty (M.env M.one)))))
    (fun a => ∃ u, M.mem u (a 1) ∧ SectionOf M (a 2) (a 3) (a 4) (a 5) u (a 0))
    (by unfold SectionOf Test; sets16410)
  change ∀ C, M.mem C B ↔ M.mem C (M.power V) ∧
    ∃ u, M.mem u Q ∧ SectionOf M V d M.empty M.one u C at c
  refine ⟨B,⟨fun _ h => ((c _).mp h).1,?_⟩,?_⟩
  · obtain ⟨R,r⟩ := M.relate B Q (push V (push d (push M.empty (M.env M.one))))
      (fun a => SectionOf M (a 2) (a 3) (a 4) (a 5) (a 1) (a 0))
      (by unfold SectionOf Test; sets16410)
    change M.Rel B Q R (fun C u => SectionOf M V d M.empty M.one u C) at r
    exact ZFCModel.trans (disjoint_codes r (fun _ h => ((c _).mp h).2)
      (fun _ _ _ _ _ _ l q => M.laws.ext _ _ fun x => (l x).trans (q x).symm)) count
  · intro u hu
    obtain ⟨C,t⟩ := M.cut V (push M.empty (push M.one (push d (M.env u))))
      (fun s => ∃ a b, M.atPair (s 0) (s 1) a ∧ M.atPair (s 0) (s 2) b ∧
        Test M (s 3) a b (s 4)) (by unfold Test; sets16410)
    exact ⟨C,(c _).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ h => ((t _).mp h).1),u,hu,t⟩,t⟩

end IU1796.History
