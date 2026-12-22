module
public import TropicalUnion15
public import Mathlib.RingTheory.Ideal.GoingUp
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {k F:Type} [Field k] [Field F] [Algebra k F]

private theorem mul_negative_span (S:Set F) (mulS:∀x∈S,∀y∈S,x*y∈S)
    (x:F) (hx:x∈Algebra.adjoin k S) :
    ∀y∈Submodule.span k S,x*y∈Submodule.span k S := by
  let N:=Submodule.span k S
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y h => exact Submodule.subset_span (mulS a ha _ h)
    | zero => simp
    | add a b _ _ h g => simpa only [mul_add] using N.add_mem h g
    | smul r a _ h => simpa only [mul_smul_comm] using N.smul_mem r h
  | algebraMap r =>
    intro y hy
    simpa only [Algebra.smul_def] using N.smul_mem r hy
  | add a b _ _ h g =>
    intro y hy
    simpa only [add_mul] using N.add_mem (h y hy) (g y hy)
  | mul a b _ _ h g =>
    intro y hy
    simpa only [mul_assoc] using h _ (g _ hy)

/-- The obstruction that the negative-weight character cone spans 1
does not change upon algebraic extension of the constants, even if the
extension is infinite and the embedding of its fields in F is not
linearly disjoint. This is a lying-over argument, not a claim that
arbitrary linear dependencies descend. -/
theorem span_one_algebraic_constants (L:IntermediateField k F) (alg:Algebra.IsAlgebraic k L)
    (S:Set F) (mulS:∀x∈S,∀y∈S,x*y∈S) :
    (1:F)∈Submodule.span L S ↔ (1:F)∈Submodule.span k S := by
  classical
  constructor
  · intro hh
    let A:=Algebra.adjoin k S
    let N:=Submodule.span k S
    let J:Ideal A:={
      carrier:={a|(a:F)∈N}
      zero_mem':=N.zero_mem
      add_mem':=fun hx hy=>N.add_mem hx hy
      smul_mem':=fun r _ hy=>mul_negative_span (k:=k) S mulS r.val r.2 _ hy}
    let B:=Algebra.adjoin A (L:Set F)
    have integralB : Algebra.IsIntegral A B := Algebra.IsIntegral.adjoin (fun x hx=>by
      have e:IsIntegral k (⟨x,hx⟩:L):=(alg.isAlgebraic _).isIntegral
      exact IsIntegral.tower_top (A:=A) (e.map (IsScalarTower.toAlgHom k L F)))
    let I:=J.map (algebraMap A B)
    have lift {y:F} (hy:y∈Submodule.span L S):∃ z:B,(z:F)=y ∧ z∈I := by
      induction hy using Submodule.span_induction with
      | mem t ht =>
        let a:A:=⟨t,Algebra.subset_adjoin ht⟩
        have mem:a∈J:=Submodule.subset_span ht
        exact ⟨algebraMap A B a,rfl,Ideal.mem_map_of_mem _ mem⟩
      | zero => exact ⟨0,rfl,I.zero_mem⟩
      | add a b _ _ h g =>
        obtain ⟨v,rfl,iv⟩:=h
        obtain ⟨w,rfl,iw⟩:=g
        exact ⟨v+w,rfl,I.add_mem iv iw⟩
      | smul l a _ h =>
        obtain ⟨v,rfl,iv⟩:=h
        let b:B:=⟨l.val,Algebra.subset_adjoin l.2⟩
        exact ⟨b*v,rfl,I.mul_mem_left b iv⟩
    obtain ⟨v,he,hv⟩:=lift hh
    have ve:v=1:=Subtype.ext he
    have eq:=I.eq_top_iff_one.mpr (ve ▸ hv)
    have inj:Function.Injective (algebraMap A B):=fun _ _ e=>Subtype.ext (congrArg (fun v:B=>(v:F)) e)
    have jt:J=⊤:=(Ideal.map_eq_top_iff _ inj integralB.isIntegral).mp eq
    exact J.eq_top_iff_one.mp jt
  · intro hh
    change (1:F)∈(Submodule.span L S).restrictScalars k
    have inc:Submodule.span k S ≤ (Submodule.span L S).restrictScalars k :=
      Submodule.span_le.mpr (fun _ h=>Submodule.subset_span h)
    exact inc hh

end EAC.ResultI.StrictCone
end
