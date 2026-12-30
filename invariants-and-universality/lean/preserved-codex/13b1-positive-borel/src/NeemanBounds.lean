import NeemanSelected
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X Q j t θ H : M.obj}

/-- One additional local bound for separating two representatives. -/
def Bounds (M : ZFCModel.{0}) (Q : M.obj) :=
  ∀ x, M.mem x Q → ∃ b, M.mem b Q ∧ M.mem x b ∧ M.isTrans b

theorem rank_bounds (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) : Bounds M (M.app H θ) := by
  intro x xh
  obtain ⟨i,hi,s⟩ := (h.2 _ (at_top _ _) _).mp xh
  have l := lim _ hi
  refine ⟨M.app H (M.succ i),(h.2 _ (at_top _ _) _).mpr ⟨_,l,fun _ m => m⟩,
    (h.2 _ (below_top l) _).mpr ⟨i,at_top _ _,s⟩,h.trans o (below_top l)⟩

private theorem bounds_iff (tq : M.isTrans Q) :
    Bounds M Q ↔ ∀ x, M.mem x Q → ∃ b, M.mem b Q ∧ M.mem x b ∧
      ∀ y, M.mem y Q → M.mem y b → ∀ z, M.mem z Q → M.mem z y → M.mem z b := by
  unfold Bounds
  refine forall_congr' fun x => imp_congr_right fun _ => exists_congr fun b =>
    and_congr_right fun bq => and_congr Iff.rfl ?_
  exact ⟨fun s y _ a z _ => s y a z,fun s y a z c =>
    s y (tq _ bq _ a) a z (tq _ (tq _ bq _ a) _ c) c⟩

theorem bounds_transfer (e : Elementary M X Q j) (tx : M.isTrans X) (tq : M.isTrans Q)
    (d : M.mem t X) : Bounds M X ↔ Bounds M Q := by
  rw [bounds_iff tx,bounds_iff tq]
  exact e.transfer3 ((((member M 0 1).and (((member M 2 1).imp
    (((member M 3 2).imp (member M 3 1)).all 3)).all 2)).some 1).all 0) d d d

end IU13B1.Neeman
