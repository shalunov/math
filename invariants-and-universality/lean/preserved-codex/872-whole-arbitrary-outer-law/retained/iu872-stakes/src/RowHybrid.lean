import BallotSearch

/-! A hybrid degree tuple uses the first argument on F and the second
argument on its complement. The defining relation uses only membership. -/
namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 4000000

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => M.El (h.space I D)

def Hybrid (M : Ops V) (F x y t : V) :=
  ∀ i v, M.App t i v ↔ (M.E i F ∧ M.App x i v) ∨ (¬ M.E i F ∧ M.App y i v)

theorem hybrid_exists (F : V) (x y : X) :
    ∃ t : X, Hybrid M F x.val y.val t.val := by
  have fx := h.space_iff.mp x.property
  have fy := h.space_iff.mp y.property
  let p := fun i v => (M.E i F ∧ M.App x.val i v) ∨ (¬ M.E i F ∧ M.App y.val i v)
  have ex (i) (hi : M.E i I) : ∃ v, M.E v D ∧ p i v ∧ ∀ w, M.E w D → p i w → w = v := by
    by_cases e : M.E i F
    · obtain ⟨v,hv,iv,u⟩ := fx.2 _ hi
      exact ⟨v,hv,.inl ⟨e,iv⟩,fun _ _ o => u _ (o.resolve_right (fun a => a.1 e)).2⟩
    · obtain ⟨v,hv,iv,u⟩ := fy.2 _ hi
      exact ⟨v,hv,.inr ⟨e,iv⟩,fun _ _ o => u _ (o.resolve_left (fun a => e a.1)).2⟩
  obtain ⟨t,ft,et⟩ := h.function I D p (by unfold p; zf_form) ex
  refine ⟨⟨t,h.space_iff.mpr ft⟩,fun i v => (et i v).trans ⟨fun a => a.2.2,?_⟩⟩
  intro iv
  have typed := iv.elim (fun a => h.app_mem fx a.2) (fun a => h.app_mem fy a.2)
  exact ⟨typed.1,typed.2,iv⟩

noncomputable def hybrid (F : V) (x y : X) : X := (h.hybrid_exists F x y).choose

theorem hybrid_spec (F : V) (x y : X) : Hybrid M F x.val y.val (h.hybrid F x y).val :=
  (h.hybrid_exists F x y).choose_spec

theorem hybrid_eq (F : V) (x y t : X) :
    Hybrid M F x.val y.val t.val ↔ t = h.hybrid F x y := by
  refine ⟨fun e => ?_,fun e => e.symm ▸ h.hybrid_spec F x y⟩
  apply Subtype.ext
  apply h.fun_ext (h.space_iff.mp t.property) (h.space_iff.mp (h.hybrid F x y).property)
  exact fun i _ v tv => (h.hybrid_spec F x y i v).mpr ((e i v).mp tv)

theorem hybrid_meet (cut : ∀ i, M.E i K ↔ M.E i F ∧ M.E i H) (x y z : X) :
    h.hybrid H (h.hybrid F x y) z = h.hybrid K x (h.hybrid H y z) := by
  apply (h.hybrid_eq _ _ _ _).mp
  intro i v
  rw [h.hybrid_spec H _ _ i v,h.hybrid_spec F _ _ i v,h.hybrid_spec H _ _ i v]
  by_cases e : M.E i H <;> simp [cut,e]

theorem row_ae_mono {p r : M.El (h.space I h.tape) → Prop}
    (full : M.AE I (h.space I h.tape) p) (imp : ∀ x, p x → r x) :
    M.AE I (h.space I h.tape) r := by
  intro k hk
  obtain ⟨O,co,hit⟩ := full k hk
  exact ⟨O,co,fun x => (hit x).imp_left (imp x)⟩

end Ops.Model
end IU872.ZF

