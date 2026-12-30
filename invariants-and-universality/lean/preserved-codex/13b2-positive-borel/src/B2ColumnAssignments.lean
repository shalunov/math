import B2ColumnSlots
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {J : V.obj → Prop} {i j Z E G : V.obj}

theorem column_assignments {n : Nat} {s t : Fin n → V.obj}
    (au : V.mem A U) (gi : V.mem γ i) (sub : V.sub i U)
    (ju : ∀ x, J x → V.mem x U) (ls : later V J i s) (lt : later V J i t)
    {u v : Nat → V.obj} (var : ∀ j, varies V i (fun x => x = A) s t (u j) (v j))
    (l : Nat → Prop) [DecidablePred l] (e : ∀ j, l j ↔ u j = A ∧ v j = A)
    (k : Nat) :
    ∃ z w a b, sharpEMFrameLater V U J i (sharpTag V n) z ∧
      sharpEMFrameLater V U J i (sharpTag V n) w ∧
      V.Map a V.omega U ∧ V.Map b V.omega U ∧ tupleAssignment V i (sharpTag V n) z w a b ∧
      (∀ j < k, if l j then A = u j else sharpExternalEnv V a j = u j) ∧
      (∀ j < k, if l j then A = v j else sharpExternalEnv V b j = v j) := by
  obtain ⟨z,hz,rz⟩ := sharp_actual_em_frame_tuple au ju ls
  obtain ⟨w,hw,rw⟩ := sharp_actual_em_frame_tuple au ju lt
  let P (x y : V.obj) := x = y ∧ V.mem x i ∨
    ∃ j, V.mem j (sharpTag V n) ∧ x = V.app z j ∧ y = V.app w j
  let r (f : Nat → V.obj) (j : Nat) := if l j then γ else f j
  have data (j) : V.mem (r u j) U ∧ V.mem (r v j) U ∧ P (r u j) (r v j) := by
    unfold r
    split
    · exact ⟨sub _ gi,sub _ gi,.inl ⟨rfl,gi⟩⟩
    rcases var j with ⟨d,h|h⟩|⟨b,a,c⟩
    · exact (‹¬ l j› ((e j).mpr ⟨h,d.symm.trans h⟩)).elim
    · exact ⟨sub _ h,d ▸ sub _ h,.inl ⟨d,h⟩⟩
    · exact ⟨a ▸ ju _ (ls.1 b).1,c ▸ ju _ (lt.1 b).1,
        .inr ⟨_,sharp_tag_lt _ _ _ b.isLt,a.symm.trans (rz b).symm,c.symm.trans (rw b).symm⟩⟩
  obtain ⟨a,b,am,bm,d,f,g⟩ := sharp_actual_em_fill_related P k (r u) (r v) data
  refine ⟨z,w,a,b,hz,hw,am,bm,g,?_,?_⟩
  · intro j h
    rw [d _ h]
    unfold r
    split
    · exact ((e j).mp ‹l j›).1.symm
    · rfl
  intro j h
  rw [f _ h]
  unfold r
  split
  · exact ((e j).mp ‹l j›).2.symm
  · rfl

end IU13B2.Dyadic.InternalTree.Loom
