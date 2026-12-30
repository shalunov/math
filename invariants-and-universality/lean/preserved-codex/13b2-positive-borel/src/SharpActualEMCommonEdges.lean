import SharpActualEMCommonStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

private theorem emCommonRel {V : ZFCModel.{0}} {C X R : V.obj} {p : V.obj → V.obj → Prop}
    (r : V.Rel C X R p) (z : V.obj) :
    V.mem z R ↔ ∃ c, V.mem c C ∧ ∃ d, V.mem d X ∧ z = V.ordered c d ∧ p c d := by
  constructor
  · intro zr
    obtain ⟨c,d,cc,dx,rfl⟩ := r.1 _ zr
    exact ⟨c,cc,d,dx,rfl,(r.2 _ _ cc dx).mp zr⟩
  · rintro ⟨c,cc,d,dx,rfl,h⟩
    exact (r.2 _ _ cc dx).mpr h

/-- A single formula for all atomic labels, with the selected tag
passed after the code stock and omega. -/
theorem sharp_actual_em_common_atom (V : ZFCModel.{0}) :
    ∃ φ : Formula, ∀ U C R (n : Nat), V.isTrans U → V.mem V.omega U → V.mem C U →
      V.Rel C V.omega R (sharpRootRead V (sharpTag V n)) →
      ∀ z, V.mem z U →
        (sharpClassSat V.mem (fun x => V.mem x U)
          (push z (push C (push V.omega (V.env (sharpTag V n))))) φ ↔ V.mem z R) := by
  let test (U : V.obj) (s : Nat → V.obj) := ∃ c, V.mem c (s 1) ∧ ∃ d, V.mem d (s 2) ∧
    s 0 = V.ordered c d ∧ ∃ e, V.mem e U ∧ ∃ k, V.mem k U ∧ ∃ i, V.mem i U ∧
      ∃ g, V.mem g U ∧ g = V.ordered e k ∧ c = V.ordered g i ∧ sharpTagAt V e (s 3) i d
  have defn : emCommon V test := by unfold test; emCommonD
  obtain ⟨φ,sat⟩ := defn
  refine ⟨φ,?_⟩
  intro U C R n tr wu cu r z zu
  refine (sat _ tr _ ?_).trans ?_
  · intro j
    rcases j with _|_|_|j
    · exact zu
    · exact cu
    · exact wu
    · exact tr _ wu _ (emCompiler_sharp_tag_natural V n)
  rw [emCommonRel r]
  constructor
  · rintro ⟨c,cc,d,dx,eq,e,_,k,_,i,_,g,_,a,b,h⟩
    exact ⟨c,cc,d,dx,eq,e,k,i,g,a,b,h⟩
  · rintro ⟨c,cc,d,dx,rfl,e,k,i,_,rfl,rfl,h⟩
    obtain ⟨gu,iu⟩ := emGD.parts tr (tr _ cu _ cc)
    obtain ⟨eu,ku⟩ := emGD.parts tr gu
    exact ⟨_,cc,d,dx,rfl,e,eu,k,ku,i,iu,_,gu,rfl,rfl,h⟩

/-- The two child codes are decomposed using the same program and
rank graph. Only the code stock and the selected tag are parameters. -/
theorem sharp_actual_em_common_child (V : ZFCModel.{0}) :
    ∃ φ : Formula, ∀ U C R (n : Nat), V.isTrans U → V.mem (sharpTag V n) U → V.mem C U →
      V.Rel C C R (sharpChildRead V (sharpTag V n)) →
      ∀ z, V.mem z U →
        (sharpClassSat V.mem (fun x => V.mem x U)
          (push z (push C (V.env (sharpTag V n)))) φ ↔ V.mem z R) := by
  let test (U : V.obj) (s : Nat → V.obj) := ∃ c, V.mem c (s 1) ∧ ∃ d, V.mem d (s 1) ∧
    s 0 = V.ordered c d ∧ ∃ e, V.mem e U ∧ ∃ k, V.mem k U ∧ ∃ i, V.mem i U ∧
      ∃ j, V.mem j U ∧ ∃ g, V.mem g U ∧ g = V.ordered e k ∧ c = V.ordered g i ∧
        d = V.ordered g j ∧ sharpTagAt V e (s 2) i j
  have defn : emCommon V test := by unfold test; emCommonD
  obtain ⟨φ,sat⟩ := defn
  refine ⟨φ,?_⟩
  intro U C R n tr nu cu r z zu
  refine (sat _ tr _ ?_).trans ?_
  · intro l
    rcases l with _|_|l
    · exact zu
    · exact cu
    · exact nu
  rw [emCommonRel r]
  constructor
  · rintro ⟨c,cc,d,dx,eq,e,_,k,_,i,_,j,_,g,_,a,b,f,h⟩
    exact ⟨c,cc,d,dx,eq,e,k,i,j,g,a,b,f,h⟩
  · rintro ⟨c,cc,d,dx,rfl,e,k,i,j,_,rfl,rfl,rfl,h⟩
    obtain ⟨gu,iu⟩ := emGD.parts tr (tr _ cu _ cc)
    obtain ⟨eu,ku⟩ := emGD.parts tr gu
    have ju := (emGD.parts tr (tr _ cu _ dx)).2
    exact ⟨_,cc,_,dx,rfl,e,eu,k,ku,i,iu,j,ju,_,gu,rfl,rfl,rfl,h⟩

end IU13B2.Dyadic.InternalTree.Loom
