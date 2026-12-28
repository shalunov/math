import IU13BNativeMSTail

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}}

def LargePred (M : ZFCModel.{u}) (U : M.obj) (P : M.obj → Prop) :=
  ∃ A, M.mem A U ∧ ∀ x, M.mem x A → P x

theorem largePred_both {k U : M.obj} (hU : Ultra M k U) {P Q : M.obj → Prop}
    (hP : LargePred M U P) (hQ : LargePred M U Q) :
    LargePred M U (fun x => P x ∧ Q x) := by
  obtain ⟨P',hp,p⟩ := hP
  obtain ⟨Q',hq,q⟩ := hQ
  obtain ⟨Z,hz,zp,zq⟩ := hU.inter _ _ hp hq
  exact ⟨Z,hz,fun a ha => ⟨p _ (zp _ ha),q _ (zq _ ha)⟩⟩

theorem largePred_mono {U : M.obj} {P Q : M.obj → Prop}
    (h : LargePred M U P) (m : ∀ x, P x → Q x) : LargePred M U Q := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA,fun x hx => m x (ha _ hx)⟩

theorem measure_product_object (A B X U V : M.obj) : ∃ W, ∀ C,
    M.mem C W ↔ M.sub C X ∧ LargePred M U (fun a =>
      LargePred M V (fun b => M.mem (M.ordered a b) C)) := by
  obtain ⟨W,h⟩ := M.cut (M.power X) (push U (push V (push A (M.env B))))
    (fun s => ∃ Y, M.mem Y (s 1) ∧ ∀ a, M.mem a Y →
      ∃ Z, M.mem Z (s 2) ∧ ∀ b, M.mem b Z → M.mem (M.ordered a b) (s 0)) (by int16410)
  refine ⟨W,fun C => ?_⟩
  rw [h,M.laws.power_spec]
  exact Iff.rfl

theorem measure_product_first {U V : M.obj}
    (hv : ∃ B, M.mem B V ∧ ∃ x, M.mem x B)
    (hne : ∀ B, M.mem B V → ∃ x, M.mem x B)
    {P : M.obj → Prop} :
    LargePred M U (fun a => LargePred M V (fun _ => P a)) ↔ LargePred M U P := by
  refine ⟨fun h => largePred_mono h ?_,fun h => largePred_mono h ?_⟩
  · rintro a ⟨B,hB,b⟩
    obtain ⟨x,hx⟩ := hne _ hB
    exact b _ hx
  · intro a h
    obtain ⟨B,hB,_⟩ := hv
    exact ⟨B,hB,fun _ _ => h⟩

theorem measure_product_increasing {k U : M.obj} (hU : Ultra M k U)
    (hk : M.Ordinal k) (hs : ∀ a, M.mem a k → ∃ d, M.mem d k ∧ M.mem a d) :
    LargePred M U (fun a => LargePred M U (fun b => ¬M.mem b a ∧ b ≠ a)) := by
  obtain ⟨X,hX⟩ := hU.nonempty
  refine ⟨X,hX,fun a ha => ?_⟩
  obtain ⟨d,hd,ad⟩ := hs _ (hU.sets _ hX _ ha)
  obtain ⟨Y,hY,avoid⟩ := ultra_tail hU hk hd
  exact ⟨Y,hY,fun b hb => ⟨fun ba => avoid b hb (hk.2.1 _ hd _ ad _ ba),
      fun e => avoid b hb (e.symm ▸ ad)⟩⟩

end IU13B1.Large
