import SimSearch224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {F P : M.obj} {l k : N M}
abbrev reg (M : Model.{u}) := IU823FO.Machine.entry M

theorem pair_eq {a b c d : N M} : cp a b = cp c d ↔ a = c ∧ b = d :=
  ⟨cp_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem s_eq {i j : N M} : S i = S j ↔ i = j := ⟨injS,congrArg _⟩
theorem zs (n : N M) : (0 : N M) ≠ S n := Ne.symm (sn _)
theorem one_s : (1 : N M) = S 0 := rfl

macro "op224"  : tactic => `(tactic|
  simp only [Row,pair_eq,s_eq,one_s,eq_self,sn,zs,false_and,and_false,
    true_and,false_or,or_false,exists_false] at *)

theorem op_oracle 
    (h : Row o F i (cp 0 0) p) :
    p = o := by
  op224
  exact h

theorem op_ident 
    (h : Row o F i (cp 1 0) p) :
    p = (fun i => i) := by
  op224
  exact h

theorem op_kon {a : N M}
    (h : Row o F i (cp (S 1) a) p) :
    p = (fun _ => a) := by
  op224
  rcases h with ⟨_,rfl,w⟩; exact w

theorem op_succ {a : N M}
    (h : Row o F i (cp (S (S 1)) a) p) :
    p = (fun j => S (reg M F a j)) := by
  op224
  rcases h with ⟨_,_,rfl,w⟩; exact w

theorem op_left {a : N M}
    (h : Row o F i (cp (S (S (S 1))) a) p) :
    p = (fun j => lo (reg M F a j)) := by
  op224
  rcases h with ⟨_,_,rfl,w⟩; exact w

theorem op_right {a : N M}
    (h : Row o F i (cp (S (S (S (S 1)))) a) p) :
    p = (fun j => hi (reg M F a j)) := by
  op224
  rcases h with ⟨_,_,rfl,w⟩; exact w

theorem op_mu {a : N M}
    (h : Row o F i (cp (S (S (S (S (S 1))))) a) p) :
    ∀ j, reg M F a (cp j (p j)) = 0 ∧ ∀ k, k < p j → reg M F a (cp j k) ≠ 0 := by
  op224
  rcases h with ⟨_,_,rfl,w⟩; exact w

theorem op_comp {a c : N M}
    (h : Row o F i (cp (S (S (S (S (S (S 1)))))) (cp a c)) p) :
    p = (fun j => reg M F a (reg M F c j)) := by
  op224
  rcases h with ⟨_,_,_,_,⟨rfl,rfl⟩,w⟩; exact w

theorem op_pair {a c : N M}
    (h : Row o F i (cp (S (S (S (S (S (S (S 1))))))) (cp a c)) p) :
    p = (fun j => cp (reg M F a j) (reg M F c j)) := by
  op224
  rcases h with ⟨_,_,_,_,⟨rfl,rfl⟩,w⟩; exact w

theorem op_prim {a c : N M}
    (h : Row o F i (cp (S (S (S (S (S (S (S (S 1)))))))) (cp a c)) p) :
    p = (fun j => iter (reg M F a (lo j)) (fun b t => reg M F c (cp (lo j) (cp b t))) (hi j)) := by
  op224
  rcases h with ⟨_,_,_,_,⟨rfl,rfl⟩,w⟩; exact w

theorem op_ifz {a c d : N M}
    (h : Row o F i (cp (S (S (S (S (S (S (S (S (S 1))))))))) (cp a (cp c d))) p) :
    p = (fun j => if reg M F a j = 0 then reg M F c j else reg M F d j) := by
  op224
  rcases h with ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl⟩,w⟩; exact w

end Joined224
