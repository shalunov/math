import CutLimits1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V I H B C L A : M.obj}

theorem Below.combine (a : Below M B) (b : Below M C)
    (u : M.sub B (M.power V)) (v : M.sub C (M.power V)) :
    ∃ E, Below M E ∧ M.sub E (M.power V) ∧ M.sub B E ∧ M.sub C E := by
  obtain ⟨k,hk,inf,x,y⟩ := a.common b
  obtain ⟨E,e⟩ := M.cut (M.power V) (push B (M.env C))
    (fun s => M.mem (s 0) (s 1) ∨ M.mem (s 0) (s 2)) (by sets16410)
  change ∀ z, M.mem z E ↔ M.mem z (M.power V) ∧ (M.mem z B ∨ M.mem z C) at e
  refine ⟨E,⟨k,hk,?_⟩,fun _ h => ((e _).mp h).1,fun _ h => (e _).mpr ⟨u _ h,.inl h⟩,
    fun _ h => (e _).mpr ⟨v _ h,.inr h⟩⟩
  obtain ⟨D,r⟩ := M.relate M.omega E (push M.empty (push B (M.env C)))
    (fun s => (s 0 = s 2 → M.mem (s 1) (s 3)) ∧ (s 0 ≠ s 2 → M.mem (s 1) (s 4)))
    (by sets16410)
  change M.Rel M.omega E D (fun i z => (i = M.empty → M.mem z B) ∧
    (i ≠ M.empty → M.mem z C)) at r
  apply cover_bound (r := D) inf (omega_le inf)
  · intro z hz
    have o := M.laws.infinity.1.1
    rcases ((e _).mp hz).2 with h|h
    · exact ⟨_,o,(r.2 _ _ o hz).mpr ⟨fun _ => h,fun n => (n rfl).elim⟩⟩
    · have t := M.laws.infinity.1.2 _ o
      exact ⟨_,t,(r.2 _ _ t hz).mpr ⟨fun l => (M.succ_ne _ l).elim,fun _ => h⟩⟩
  · intro i _ D d
    by_cases l : i = M.empty
    · exact ZFCModel.trans (sub_bound (fun _ h =>
        ((domain_rel r _ _).mp ((d _).mp h).2).2.2.1 l)) x
    · exact ZFCModel.trans (sub_bound (fun _ h =>
        ((domain_rel r _ _).mp ((d _).mp h).2).2.2.2 l)) y

theorem sections {P : M.obj → M.obj → Prop} (h : Below M I) (p : M.Rel I V H P) :
    ∃ B, Below M B ∧ M.sub B (M.power V) ∧ ∀ i, M.mem i I → Defines M B V (P i) := by
  obtain ⟨B,d⟩ := M.cut (M.power V) (push I (push V (M.env H)))
    (fun s => ∃ i, M.mem i (s 1) ∧ ∀ x, M.mem x (s 0) ↔ M.mem x (s 2) ∧
      M.atPair (s 3) i x) (by sets16410)
  change ∀ C, M.mem C B ↔ M.mem C (M.power V) ∧
    ∃ i, M.mem i I ∧ ∀ x, M.mem x C ↔ M.mem x V ∧ M.atPair H i x at d
  refine ⟨B,h.mono ?_,fun _ c => ((d _).mp c).1,?_⟩
  · obtain ⟨T,t⟩ := M.relate B I (push V (M.env H))
      (fun s => ∀ x, M.mem x (s 0) ↔ M.mem x (s 2) ∧ M.atPair (s 3) (s 1) x)
      (by sets16410)
    change M.Rel B I T (fun C i => ∀ x, M.mem x C ↔ M.mem x V ∧ M.atPair H i x) at t
    exact disjoint_codes t (fun _ c => ((d _).mp c).2)
      (fun _ _ _ _ _ _ l r => M.laws.ext _ _ (fun z => (l z).trans (r z).symm))
  · intro i hi
    obtain ⟨C,c⟩ := M.cut V (push H (M.env i))
      (fun s => M.atPair (s 1) (s 2) (s 0)) (by sets16410)
    change ∀ x, M.mem x C ↔ M.mem x V ∧ M.atPair H i x at c
    exact ⟨C,(d _).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ e => ((c _).mp e).1),i,hi,c⟩,
      fun x => (c _).trans (and_congr_right (fun hx => p.2 _ _ hi hx))⟩

end IU1796.History
