import SharpActualEMClassSlotsLabels

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U H : V.obj → Prop} {C R : V.obj}

private theorem emClassREq {X : V.obj} {p : V.obj → V.obj → Prop}
    (r : V.Rel C X R p) (z : V.obj) :
    V.mem z R ↔ ∃ c, V.mem c C ∧ ∃ d, V.mem d X ∧ z = V.ordered c d ∧ p c d := by
  constructor
  · intro zr
    obtain ⟨c,d,cc,dx,rfl⟩ := r.1 _ zr
    exact ⟨c,cc,d,dx,rfl,(r.2 _ _ cc dx).mp zr⟩
  · rintro ⟨c,cc,d,dx,rfl,h⟩
    exact (r.2 _ _ cc dx).mpr h

theorem sharp_actual_em_class_padded_atom_def
    (tr : emClassTrans V U) (sub : ∀ x, H x → U x)
    (wh : H V.omega) (oh : ∀ n : Nat, H (sharpTag V n)) (ch : H C)
    (n : Nat) (r : V.Rel C V.omega R (sharpRootRead V (sharpTag V n))) :
    emClassSlotDef V U H R := by
  let v := push C (push V.omega (V.env (sharpTag V n)))
  have vh (j : Nat) : H (v j) := by
    rcases j with _|_|j
    · exact ch
    · exact wh
    · exact oh n
  let test (s : Nat → V.obj) := ∃ c, V.mem c (s 1) ∧ ∃ d, V.mem d (s 2) ∧
    s 0 = V.ordered c d ∧ ∃ e, U e ∧ ∃ k, U k ∧ ∃ i, U i ∧
      ∃ g, U g ∧ g = V.ordered e k ∧ c = V.ordered g i ∧ sharpTagAt V e (s 3) i d
  refine emClassGD.slot sub v vh test ?_ ?_
  · unfold test
    emClassGrammarD tr
  intro z zu
  rw [emClassREq r]
  constructor
  · rintro ⟨c,cc,d,dx,rfl,e,k,i,_,rfl,rfl,h⟩
    obtain ⟨gu,iu⟩ := emClassGD.parts tr (tr _ (sub _ ch) _ cc)
    obtain ⟨eu,ku⟩ := emClassGD.parts tr gu
    exact ⟨_,cc,d,dx,rfl,e,eu,k,ku,i,iu,_,gu,rfl,rfl,h⟩
  · rintro ⟨c,cc,d,dx,eq,e,_,k,_,i,_,g,_,a,b,h⟩
    exact ⟨c,cc,d,dx,eq,e,k,i,g,a,b,h⟩

theorem sharp_actual_em_class_padded_child_def
    (tr : emClassTrans V U) (sub : ∀ x, H x → U x)
    (oh : ∀ n : Nat, H (sharpTag V n)) (ch : H C)
    (n : Nat) (r : V.Rel C C R (sharpChildRead V (sharpTag V n))) :
    emClassSlotDef V U H R := by
  let v := push C (V.env (sharpTag V n))
  have vh (j : Nat) : H (v j) := by
    cases j with
    | zero => exact ch
    | succ _ => exact oh n
  let test (s : Nat → V.obj) := ∃ c, V.mem c (s 1) ∧ ∃ d, V.mem d (s 1) ∧
    s 0 = V.ordered c d ∧ ∃ e, U e ∧ ∃ k, U k ∧ ∃ i, U i ∧
      ∃ j, U j ∧ ∃ g, U g ∧ g = V.ordered e k ∧ c = V.ordered g i ∧
        d = V.ordered g j ∧ sharpTagAt V e (s 2) i j
  refine emClassGD.slot sub v vh test ?_ ?_
  · unfold test
    emClassGrammarD tr
  intro z zu
  rw [emClassREq r]
  constructor
  · rintro ⟨c,cc,d,dx,rfl,e,k,i,j,_,rfl,rfl,rfl,h⟩
    obtain ⟨gu,iu⟩ := emClassGD.parts tr (tr _ (sub _ ch) _ cc)
    obtain ⟨eu,ku⟩ := emClassGD.parts tr gu
    have ju := (emClassGD.parts tr (tr _ (sub _ ch) _ dx)).2
    exact ⟨_,cc,_,dx,rfl,e,eu,k,ku,i,iu,j,ju,_,gu,rfl,rfl,rfl,h⟩
  · rintro ⟨c,cc,d,dx,eq,e,_,k,_,i,_,j,_,g,_,a,b,f,h⟩
    exact ⟨c,cc,d,dx,eq,e,k,i,j,g,a,b,f,h⟩

end IU13B2.Dyadic.InternalTree.Loom
