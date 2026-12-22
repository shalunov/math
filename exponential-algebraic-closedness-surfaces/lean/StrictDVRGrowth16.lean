module
public import StrictNestedRecords16
public import ProjectiveAdaptedRank15
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

open IsLocalRing Pivot15.Gauss Module
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [IsDiscreteValuationRing D]
abbrev Fr (D:Type) [CommRing D] [IsDomain D]:=FractionRing D
abbrev regSpace (D:Type) [CommRing D] [IsDomain D] [Algebra ℂ D]:Submodule ℂ (Fr D):=(IsScalarTower.toAlgHom ℂ D (Fr D)).range.toSubmodule
def intRow {A:Type} [CommRing A] (v:Fin n→A):Row n→ₗ[ℤ] A:=
  ∑i,(LinearMap.proj (R:=ℤ) (φ:=fun _:Fin n=>ℤ) i).smulRight (v i)
theorem intRow_eq {A:Type} [CommRing A] (v:Fin n→A)(r:Row n):intRow v r=∑i,(r i:A)*v i:=by
  simp [intRow,LinearMap.sum_apply,zsmul_eq_mul]
def poleTest (x:Fin n→Fr D)(π:D)(a:ℕ):Row n→ₗ[ℤ](Fr D⧸regSpace D):=
  ((regSpace D).mkQ.restrictScalars ℤ).comp (intRow (fun i=>(algebraMap D _ π)^a*x i))
theorem poleTest_zero (x:Fin n→Fr D)(π:D)(a:ℕ)(r:Row n):
    poleTest x π a r=0 ↔ ∃z:D,algebraMap D _ z=(algebraMap D _ π)^a*intRow x r:=by
  change Submodule.Quotient.mk (intRow _ r)=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero,intRow_eq,intRow_eq,Finset.mul_sum]
  change (∃z:D,algebraMap D _ z=_) ↔ _
  simp only [mul_left_comm]
theorem high_vanish (π:D)(irr:Irreducible π)(a b:ℕ)(gap:a<b)(x:Fr D)(c d:D)
    (fast:algebraMap D (Fr D) c=(algebraMap D _ π)^b*x)
    (slow:algebraMap D (Fr D) d=(algebraMap D _ π)^a*x):residue D c=0:=by
  have eq:c=π^(b-a)*d:=by
    apply IsFractionRing.injective D (Fr D)
    rw [fast,map_mul,map_pow,slow,←mul_assoc,←pow_add,show b-a+a=b by omega]
  have z:residue D π=0:=(residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr irr.not_isUnit)
  rw [eq,map_mul,map_pow,z,zero_pow (by omega : b-a ≠ 0),zero_mul]
theorem actual_pole_records {W:Set (Point n)} {R:Point n→Prop}{X:Set (Vec n)}
    (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)(B:Rows m n)(bs:Sat B)
    (fd:DefRows W X B)(mini:∀r, r < m → ∀C:Rows r n,¬DefRows W X C)
    (x:Fin n→Fr D)(π:D)(irr:Irreducible π)(a b:ℕ)(gap:a<b)
    (fast:Fin n→D)(readF:∀i,algebraMap D (Fr D) (fast i)=(algebraMap D _ π)^b*x i)(hit:∃j,residue D (fast j)≠0)
    (core:Fin m→D)(readB:∀i,algebraMap D (Fr D) (core i)=(algebraMap D _ π)^a*intRow x (B i)):
    ∃(U H:Rows n n)(slow:Set (Fin n))(e:Fin m↪Fin n)(k:ℕ)(g:Fin k↪Fin n),
      U*H=1 ∧ H*U=1 ∧ slow.Nonempty ∧ slow≠Set.univ ∧ selectRows e*U=B ∧ range e⊆slow ∧ range g=slowᶜ ∧
      (∀v,(∃z:D,algebraMap D _ z=(algebraMap D _ π)^a*intRow x (v ᵥ* U)) ↔ Supported slow v) ∧
      CompleteRecord (pairMap U '' V) slow ∅ e ∧ CompleteRecord (pairMap U '' V) slowᶜ slow g:=by
  letI : IsTorsionFree ℤ ((Fr D)⧸regSpace D):=IsTorsionFree.of_smul_eq_zero (fun z v eq=>by
    rw [←Int.cast_smul_eq_zsmul ℂ] at eq;rcases smul_eq_zero.mp eq with h|h
    · left;exact_mod_cast h
    · exact Or.inr h)
  let G:=poleTest x π a
  have cin:∀i,G (B i)=0:=fun i=>(poleTest_zero ..).mpr ⟨core i,readB i⟩
  have out:∃v,G v≠0:=by
    obtain ⟨i,ne⟩:=hit
    refine ⟨(1:Rows n n) i,fun h=>?_⟩
    obtain ⟨d,de⟩:=(poleTest_zero ..).mp h
    have eq:intRow x ((1:Rows n n) i)=x i:=by rw [intRow_eq];simp [Matrix.one_apply]
    rw [eq] at de
    exact ne (high_vanish π irr a b gap _ (fast i) d (readF i) de)
  obtain ⟨U,H,S,e,k,g,r,l,hn,pr,back,sub,compl,test,P,Q⟩:=nested_records hq sf st M B bs fd mini G cin out
  exact ⟨U,H,S,e,k,g,r,l,hn,pr,back,sub,compl,fun v=>(poleTest_zero ..).symm.trans (test v),P,Q⟩
end EAC.ResultI.Weighted15.Block16
end
