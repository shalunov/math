import IU883Domain
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

open IU883.Causal
theorem bx_bit (a b : N M) : bool (bx a b) = bx a b := by
  unfold bx; split
  · exact bb _
  · split <;> simp

theorem zero_raw (z : Real M) (i : N M) : bit (rowZero z) i = headBit z i := by
  rw [zero_bit,headBit,recover]
  split
  · exact bit_bool _ _
  · split
    · exact b0
    · exact bx_bit _ _

theorem same_raw (z : Real M) (i : N M) :
    bit (rowZero z) i = bit (rowOne z) i ↔ bit z (ev i) = 0 := by
  rw [one_bit,otherBit,← zero_raw,bx_bit]
  rcases binary (rowZero z) i with a|a <;> rcases binary z (ev i) with b|b <;>
    simp [a,b,bx,nz,Ne.symm nz]

theorem back_agrees (z : Real M) (i : N M) :
    memory (rowZero z) (rowOne z) i = backState z i := by
  apply D.ind (r:=fun j => memory (rowZero z) (rowOne z) j = backState z j) _ _ _ i
  · have j := Num.norm (V.root M)
    exact (state_num _ _ j).eq (back_v (RV.const _) j)
  · rw [initial,back_initial]
  · intro j h
    rw [update,back_update,advance,h]
    by_cases e : bit z (ev j) = 0
    · rw [ite_eq_left e,ite_eq_left ((same_raw _ _).mpr e)]
    · rw [ite_eq_right e,ite_eq_right (fun k => e ((same_raw _ _).mp k)),zero_raw]; rfl

theorem recode_flag (z : Real M) (i : N M) :
    bit (Causal.encode (rowZero z) (rowOne z)) (ev i) = bit z (ev i) := by
  rw [read_flag,flag]
  rcases binary z (ev i) with h|h
  · rw [ite_eq_left ((same_raw _ _).mpr h),h]
  · rw [ite_eq_right (fun l => nz (h.symm.trans ((same_raw _ _).mp l))),h]

theorem recode_data (z : Real M) (i : N M)
    (h : bit z (ev i) = 0 ∨ ¬ Clear (rowZero z) (rowOne z) i) :
    bit (Causal.encode (rowZero z) (rowOne z)) (S (ev i)) = bit z (S (ev i)) := by
  by_cases g : bit z (ev i) = 0
  · rw [(common_symbol ((same_raw _ _).mpr g)).2,zero_raw,headBit,recover,ite_eq_left g]
  have k : backState z i ≠ 0 := fun t =>
    h.resolve_left g (state_clear ((back_agrees z i).trans t))
  rw [read_payload,payload,emit,ite_eq_right (fun l => g ((same_raw _ _).mp l)),
    back_agrees,ite_eq_right k,zero_raw,headBit,recover,ite_eq_right g,ite_eq_right k,
    bxlaw,bit_bool]

/-- Even an arbitrary inverse image under the compact carrier is usable.
Only a first disagreement payload can fail the normalization convention. -/
theorem recode (z : Real M) : E0 (Causal.encode (rowZero z) (rowOne z)) z := by
  by_cases e : ∃ i, bit z (ev i) ≠ 0
  · obtain ⟨i,l⟩ := e
    refine ⟨ev (S i),fun j t => ?_⟩
    rcases parity j with ⟨n,rfl|rfl⟩
    · exact recode_flag z n
    · exact recode_data z n (.inr fun c => l ((same_raw _ _).mp
        (c i (Sle.mp (high_parts t)))))
  · refine ⟨0,fun j _ => ?_⟩
    rcases parity j with ⟨n,rfl|rfl⟩
    · exact recode_flag z n
    · exact recode_data z n (.inl (byContradiction fun h => e ⟨n,h⟩))

theorem inverse_tail (e : E0 x y) :
    SamePair (rowZero x) (rowOne x) (rowZero y) (rowOne y) :=
  converse ((recode x).trans (e.trans (recode y).symm))

end IU883.Global
