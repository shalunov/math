import SharpActualEMSlotLabels

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U H C R : V.obj}

private theorem emREq {X : V.obj} {p : V.obj → V.obj → Prop}
    (r : V.Rel C X R p) (z : V.obj) :
    V.mem z R ↔ ∃ c, V.mem c C ∧ ∃ d, V.mem d X ∧ z = V.ordered c d ∧ p c d := by
  constructor
  · intro zr
    obtain ⟨c,d,cc,dx,rfl⟩ := r.1 _ zr
    exact ⟨c,cc,d,dx,rfl,(r.2 _ _ cc dx).mp zr⟩
  · rintro ⟨c,cc,d,dx,rfl,h⟩
    exact (r.2 _ _ cc dx).mpr h

theorem sharp_actual_em_padded_atom_def
    (tr : V.isTrans U) (sub : V.sub H U)
    (wh : V.mem V.omega H) (oh : V.sub V.omega H) (ch : V.mem C H)
    (n : Nat) (r : V.Rel C V.omega R (sharpRootRead V (sharpTag V n))) :
    emSlotDef V U H R := by
  let v := push C (push V.omega (V.env (sharpTag V n)))
  have vh (j : Nat) : V.mem (v j) H := by
    rcases j with _|_|j
    · exact ch
    · exact wh
    · exact oh _ (emCompiler_sharp_tag_natural V n)
  let test (s : Nat → V.obj) := ∃ c, V.mem c (s 1) ∧ ∃ d, V.mem d (s 2) ∧
    s 0 = V.ordered c d ∧ ∃ e, V.mem e U ∧ ∃ k, V.mem k U ∧ ∃ i, V.mem i U ∧
      ∃ g, V.mem g U ∧ g = V.ordered e k ∧ c = V.ordered g i ∧ sharpTagAt V e (s 3) i d
  refine emGD.slot sub v vh test ?_ ?_
  · unfold test
    emGrammarD tr
  intro z zu
  rw [emREq r]
  constructor
  · rintro ⟨c,cc,d,dx,rfl,e,k,i,_,rfl,rfl,h⟩
    obtain ⟨gu,iu⟩ := emGD.parts tr (tr _ (sub _ ch) _ cc)
    obtain ⟨eu,ku⟩ := emGD.parts tr gu
    exact ⟨_,cc,d,dx,rfl,e,eu,k,ku,i,iu,_,gu,rfl,rfl,h⟩
  · rintro ⟨c,cc,d,dx,eq,e,_,k,_,i,_,g,_,a,b,h⟩
    exact ⟨c,cc,d,dx,eq,e,k,i,g,a,b,h⟩

theorem sharp_actual_em_padded_child_def
    (tr : V.isTrans U) (sub : V.sub H U)
    (oh : V.sub V.omega H) (ch : V.mem C H)
    (n : Nat) (r : V.Rel C C R (sharpChildRead V (sharpTag V n))) :
    emSlotDef V U H R := by
  let v := push C (V.env (sharpTag V n))
  have vh (j : Nat) : V.mem (v j) H := by
    cases j with
    | zero => exact ch
    | succ _ => exact oh _ (emCompiler_sharp_tag_natural V n)
  let test (s : Nat → V.obj) := ∃ c, V.mem c (s 1) ∧ ∃ d, V.mem d (s 1) ∧
    s 0 = V.ordered c d ∧ ∃ e, V.mem e U ∧ ∃ k, V.mem k U ∧ ∃ i, V.mem i U ∧
      ∃ j, V.mem j U ∧ ∃ g, V.mem g U ∧ g = V.ordered e k ∧ c = V.ordered g i ∧
        d = V.ordered g j ∧ sharpTagAt V e (s 2) i j
  refine emGD.slot sub v vh test ?_ ?_
  · unfold test
    emGrammarD tr
  intro z zu
  rw [emREq r]
  constructor
  · rintro ⟨c,cc,d,dx,rfl,e,k,i,j,_,rfl,rfl,rfl,h⟩
    obtain ⟨gu,iu⟩ := emGD.parts tr (tr _ (sub _ ch) _ cc)
    obtain ⟨eu,ku⟩ := emGD.parts tr gu
    have ju := (emGD.parts tr (tr _ (sub _ ch) _ dx)).2
    exact ⟨_,cc,_,dx,rfl,e,eu,k,ku,i,iu,j,ju,_,gu,rfl,rfl,rfl,h⟩
  · rintro ⟨c,cc,d,dx,eq,e,_,k,_,i,_,j,_,g,_,a,b,f,h⟩
    exact ⟨c,cc,d,dx,eq,e,k,i,j,g,a,b,f,h⟩

end IU13B2.Dyadic.InternalTree.Loom
