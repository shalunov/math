import GroundMacros1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {f : A → Prop} (U : Space M)

/- Only the finitely many variable projections and constants used by the
    derivation have to be placed into the pure membership environment. -/
include U in
theorem defin_finite (d : Defin M V f) :
    ∃ S : Set (A → ZFSet.{u}), S.Finite ∧ ∀ e : Env M A,
      (∀ x ∈ S, V x → Nonempty (Slot e x)) → Nonempty (Test e f) := by
  induction d with
  | @eq _ _ x y hx hy =>
    refine ⟨{x,y},by simp,fun e slot => ⟨Test.eq
      (slot _ (by simp) hx).some (slot _ (by simp) hy).some⟩⟩
  | @mem _ _ x y hx hy =>
    refine ⟨{x,y},by simp,fun e slot => ⟨Test.mem
      (slot _ (by simp) hx).some (slot _ (by simp) hy).some⟩⟩
  | @pairIs _ _ x y z hx hy hz =>
    refine ⟨{x,y,z},by simp,fun e slot => ⟨Test.pairIs U
      (slot _ (by simp) hx).some (slot _ (by simp) hy).some (slot _ (by simp) hz).some⟩⟩
  | @edge _ _ x y z hx hy hz =>
    refine ⟨{x,y,z},by simp,fun e slot => ⟨Test.edge U
      (slot _ (by simp) hx).some (slot _ (by simp) hy).some (slot _ (by simp) hz).some⟩⟩
  | @cert _ _ c x hc hx =>
    refine ⟨{c,x},by simp,fun e slot => ⟨testCert U
      (slot _ (by simp) hc).some (slot _ (by simp) hx).some⟩⟩
  | @fe _ _ c o p x y hc ho hp hx hy =>
    refine ⟨{c,o,p,x,y},by simp,fun e slot => ⟨testFE U
      (slot _ (by simp) hc).some (slot _ (by simp) ho).some (slot _ (by simp) hp).some (slot _ (by simp) hx).some (slot _ (by simp) hy).some⟩⟩
  | @fm _ _ c o p x y hc ho hp hx hy =>
    refine ⟨{c,o,p,x,y},by simp,fun e slot => ⟨testFM U
      (slot _ (by simp) hc).some (slot _ (by simp) ho).some (slot _ (by simp) hp).some (slot _ (by simp) hx).some (slot _ (by simp) hy).some⟩⟩
  | conj _ _ a b =>
    obtain ⟨S,s,h⟩ := a
    obtain ⟨T,t,k⟩ := b
    exact ⟨_,s.union t,fun e q => ⟨Test.and (h e (fun x i => q x (.inl i))).some
      (k e (fun x i => q x (.inr i))).some⟩⟩
  | disj _ _ a b =>
    obtain ⟨S,s,h⟩ := a
    obtain ⟨T,t,k⟩ := b
    exact ⟨_,s.union t,fun e q => ⟨Test.or (h e (fun x i => q x (.inl i))).some
      (k e (fun x i => q x (.inr i))).some⟩⟩
  | neg _ a =>
    obtain ⟨S,s,h⟩ := a
    exact ⟨S,s,fun e q => ⟨Test.not (h e q).some⟩⟩
  | @ex A V f _ a =>
    obtain ⟨S,s,h⟩ := a
    let r := fun (x : A → ZFSet.{u}) (w : ZFSet.{u} × A) => x w.2
    have j : Function.Injective r := by
      intro x y k
      exact funext fun i => congrFun k (∅,i)
    refine ⟨r ⁻¹' S,s.preimage j.injOn,?_⟩
    intro e q
    refine ⟨Test.ex (h e.more ?_).some⟩
    intro v i k
    cases k with
    | new => exact ⟨Slot.new⟩
    | old w => exact ⟨(q _ i w).some.up⟩

end IU1634.Internal
