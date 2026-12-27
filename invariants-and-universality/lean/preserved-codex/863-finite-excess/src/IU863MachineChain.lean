import IU863MachineRow
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Search
open Machine Prefix
variable {P : N M → Prop} {p n i j : N M} {r s : Real M} {o : Fn M}
variable {B F : M.obj}

theorem Universal.machine (u : Universal o P) (localP : LocalPred M P)
    (a : Exact P p (bit r)) (run : Execution (bit r) n B F) (k : N M) :
    ∀ j, j < n → ∀ x y,
      Raw P (sub p (cp n (cp k (pack M B n)))) j x y ↔ Machine.entry M F j x = y := by
  let c := cp n (cp k (pack M B n))
  let t := sub p c
  have e : Exact P (hi t) (bit r) := by simpa only [t,sub,hi_cp] using a
  let W := fun j => ∀ x y, Raw P t j x y ↔ Machine.entry M F j x = y
  suffices ∀ m : N M, ∀ j, j < m → j < n → W j from fun j h => this n j h h
  intro m
  apply D.ind (r:=fun m => ∀ j, j < m → j < n → W j) _ (fun i l => (lt0 _ l).elim) _ m
  · apply D.allN; apply D.imp; · fg
    apply D.imp; · fg
    unfold W Raw addr Machine.entry
    apply D.allN; apply D.allN; apply D.iff
    · apply localP; fg
    fg
  intro i h j l d
  rcases ltS.mp l with hj|g
  · subst j
    intro x y
    rw [u]
    have v : ∀ j, j < i → W j := fun j l => h j l (trans l d)
    have h' : ∀ w, Fire o P t i x y w ↔ Op P t x y w (val M B i) := by
      intro w
      have y' : lo t = S c := lo_cp _ _
      simp only [Fire,y',sn,false_and,false_or,ne_eq,not_false_eq_true,true_and,pred_s]
      rw [show codeAt c i = val M B i from code_pack B n k i d]
    exact (exists_congr h').trans (op_exact e (run i d).2 v _ _)
  exact h j g d

theorem Universal.child (u : Universal o P) (localP : LocalPred M P)
    (a : Exact P p (bit r)) (c : ReadsProgram r s i) :
    Exact P (sub p i) (bit s) := by
  obtain ⟨n,k,B,F,rfl,l,_,d,v⟩ := c
  rw [v]
  unfold Exact Read
  have q : reg (sub p (cp n (cp k (pack M B n)))) = k := by
    rw [reg,sub,lo_cp,pred_s,hi_cp,lo_cp]
  rw [q]
  exact u.machine localP a d k k l

theorem Universal.root (u : Universal o P) (i : N M) :
    Exact P (cp 0 i) (fun x => o (plus (ev x) i)) := by
  intro x y
  unfold Read
  rw [u]
  simp only [Fire,lo_cp,hi_cp,true_and,ne_eq,not_true_eq_false,false_and,or_false]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

theorem Universal.left (u : Universal (bit (join r s)) P) :
    Exact P (cp 0 0) (bit r) := by
  have h := u.root 0
  have e : (fun x => bit (join r s) (plus (ev x) 0)) = bit r :=
    funext (fun i => by rw [p0,ev,(join_spec _ _ i).1])
  rwa [e] at h

theorem Universal.right (u : Universal (bit (join r s)) P) :
    Exact P (cp 0 1) (bit s) := by
  have h := u.root 1
  have e : (fun x => bit (join r s) (plus (ev x) 1)) = bit s := by
    funext i
    change bit (join r s) (plus (ev i) (S 0)) = _
    rw [ps,p0,ev,(join_spec _ _ i).2]
  rwa [e] at h

end Search

end IU863.Labels
end
