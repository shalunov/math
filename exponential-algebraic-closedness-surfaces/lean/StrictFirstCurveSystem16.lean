module
public import StrictFirstToricConstants16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra Cardinal
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Count.HP.Path.Relative.Slab
variable {F K:Type} [Field F] [Field K] [Algebra F K] [CharZero F] [CharZero K] {b:ℕ}
def weight (D:Derivation F K K)(x:Row b→+K):Row b→+K:=D.toAddMonoidHom.comp x
theorem curve_system (u:K)(tr:Transcendental F u)(degree:trdeg F K≤1)
    (closed:∀x:K,IsAlgebraic F x→∃a:F,x=algebraMap F K a)
    (x:Row b→+K)(free:∀i,i≠0→Transcendental F (x i)):
    ∃(δ:Derivation F K K)(D:Derivation F (LF K b) (LF K b)),δ u=1 ∧
      (∀p:LaurentRing K b,D (liftL p)=liftL (twisted δ (weight δ x) p)) ∧
      (∀z:K,D (algebraMap K _ z)=algebraMap K _ (δ z)) ∧
      (∀z:LF K b,D z=0→∃a:F,z=algebraMap F _ a) ∧
      ∀i:Row b,D (liftL (single i 1))=algebraMap K _ (δ (x i))*liftL (single i 1):=by
  obtain ⟨δ,_,one,_⟩:=Count.HP.Path.Residue.residue_field u 0 tr 0 (fun _=>1) (fun _=>one_ne_zero)
  have co(y:K)(d:δ y=0):∃a:F,y=algebraMap F _ a:=by
    apply closed y
    by_contra h
    have bad:=ext_on_parameter degree y h δ 0 d
    simp [bad] at one
  let w:=weight δ x
  have sep:Separate δ w:=by
    intro i j neq a an
    have diff:=sub_ne_zero.mpr (Ne.symm neq)
    have law:=rank_one_log_obstruction degree u tr δ one (x (j-i)) a an (free _ diff)
    change δ a≠a*(δ (x j)-δ (x i))
    simpa only [map_sub] using law
  obtain ⟨D,ex⟩:=fraction_derivation (F:=LF K b) (twisted δ w)
  refine ⟨δ,D,one,ex,?_,no_new_constants δ w sep co D ex,?_⟩
  · intro z
    rw [IsScalarTower.algebraMap_apply K (LaurentRing K b) (LF K b) z,
      IsScalarTower.algebraMap_apply K (LaurentRing K b) (LF K b) (δ z),ex,twisted_scalar]
  · intro i
    rw [ex,twisted_single,Algebra.smul_def]
    change algebraMap (LaurentRing K b) (LF K b) (_*_)=_
    rw [map_mul,←IsScalarTower.algebraMap_apply];rfl
end EAC.ResultI.Weighted15.Leaf16.First
end

