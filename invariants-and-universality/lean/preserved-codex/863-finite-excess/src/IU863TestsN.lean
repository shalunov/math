import IU863LiftVote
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
variable {o a b : Fn M} {P Q : N M → Prop}

def sign (M : Model.{u}) (P : Prop) : N M := if P then 0 else 1
@[simp] theorem sign_iff (P : Prop) : sign M P = 0 ↔ P := by
  by_cases h : P <;> simp [sign,h,nz]

def Test (o : Fn M) (P : N M → Prop) :=
  Computes o (fun i => sign M (P i))

theorem Test.pull (p : Test o P) (d : Computes o a) :
    Test o (fun i => P (a i)) := Computes.ap p d

theorem Test.form (p : Test o P) (d : Num A i) : D A (fun t => P (i t)) :=
  let u : Computes o (fun t => sign M (P t)) := p
  (((FnV.fixed u.1).call d).eq (Num.const _)).congr (fun _ => sign_iff _)

theorem Test.eq (d : Computes o a) (e : Computes o b) :
    Test o (fun i => a i = b i) := by
  apply (d.iflt e (.kon 1) (e.iflt d (.kon 1) (.kon 0))).cong
  intro i
  rcases split_lt (a i) (b i) with h|h|h
  · simp [h,sign,ne_of_lt h]
  · simp [h,ir,sign]
  simp [nlt (.inr h),h,sign,Ne.symm (ne_of_lt h)]

theorem Test.lt (d : Computes o a) (e : Computes o b) :
    Test o (fun i => a i < b i) := d.iflt e (.kon _) (.kon _)

theorem Test.neg (u : Test o P) : Test o (fun i => ¬ P i) := by
  apply (Computes.ifz u (.kon 1) (.kon 0)).cong
  intro i; by_cases h : P i <;> simp [h,sign,nz]

theorem Test.and (u : Test o P) (v : Test o Q) :
    Test o (fun i => P i ∧ Q i) := by
  apply (Computes.ifz u v (.kon 1)).cong
  intro i; by_cases h : P i <;> simp [h,sign,nz]

theorem Test.or (u : Test o P) (v : Test o Q) :
    Test o (fun i => P i ∨ Q i) := by
  apply (Computes.ifz u (.kon 0) v).cong
  intro i; by_cases h : P i <;> simp [h,sign,nz]

def checkAll (f : Fn M) (x : N M) := iter (0 : N M)
  (fun j t => if t = 0 then f (cp x j) else 1)

theorem checkAll_iff (d : Inside a) (x n : N M) :
    checkAll a x n = 0 ↔ ∀ j, j < n → a (cp x j) = 0 := by
  have s : Step (fun j t => if t = 0 then a (cp x j) else 1) := by
    obtain ⟨g,rfl⟩ := d.repr
    intro Γ A i j u v; fg
  apply D.ind (r:=fun n => checkAll a x n = 0 ↔ ∀ j, j < n → a (cp x j) = 0) _ _ _ n
  · obtain ⟨g,rfl⟩ := d.repr
    unfold checkAll; fx
  · rw [checkAll,iter_zero _ s]
    exact iff_of_true rfl (fun i v => (lt0 _ v).elim)
  intro n h
  rw [checkAll,iter_succ _ s]
  change (if checkAll a x n = 0 then a (cp x n) else 1) = 0 ↔ _
  by_cases e : checkAll a x n = 0
  · rw [ite_eq_left e]
    refine ⟨fun b i v => ?_,fun y => y _ (next _)⟩
    exact (ltS.mp v).elim (fun f => f.symm ▸ b) (h.mp e i)
  rw [ite_eq_right e]
  exact iff_of_false nz (fun v => e (h.mpr (fun i y => v i (trans y (next _)))))

theorem Test.all {R : N M → N M → Prop} (d : Computes o a)
    (e : Test o (fun i => R (lo i) (hi i))) :
    Test o (fun i => ∀ j, j < a i → R i j) := by
  let f := fun i : N M => sign M (R (lo i) (hi i))
  have c : Computes o f := e
  have t : Computes o (fun i => checkAll f i (a i)) :=
    Computes.loop (s:=fun i j t => if t = 0 then f (cp i j) else 1)
      d (.kon _) (Computes.ident.right.right.ifz
        (c.ap (Computes.ident.left.pair Computes.ident.right.left)) (.kon _))
  apply (t.ifz (.kon 0) (.kon 1)).cong
  intro i
  have h : checkAll f i (a i) = 0 ↔ ∀ j, j < a i → R i j := by
    simpa only [f,lo_cp,hi_cp,sign_iff] using checkAll_iff c.1 i (a i)
  simp only [h,sign]
end Search

end IU863.Labels
end
