module
public import JointGroupsCyclicFormExact
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Finsupp.ToDFinsupp

@[expose] public section
open scoped DirectSum
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def killedBy (A : Type u) [AddCommGroup A] (m : ℕ) : AddSubgroup A :=
  (m • AddMonoidHom.id A).ker

theorem mem_killedBy {A : Type u} [AddCommGroup A] {m : ℕ} {a : A} :
    a ∈ killedBy A m ↔ m • a = 0 :=
  AddMonoidHom.mem_ker

abbrev RationalCircle := AddCircle (1 : ℚ)

def circleCyclicEquiv {n : ℕ} (hn : 0 < n) : IntCyclic n ≃+ killedBy RationalCircle n := by
  let c : RationalCircle := ↑(1 / (n : ℚ))
  have : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  have hc : addOrderOf c = n := by
    simpa only [Nat.cast_one,mul_one] using
      (AddCircle.addOrderOf_div_of_gcd_eq_one (p:=(1:ℚ)) (m:=1) hn (Nat.gcd_one_left n))
  let f := zmultiplesHom RationalCircle c
  have hker : f.ker = AddSubgroup.zmultiples (n : ℤ) := by rw [show f.ker = _ from zmultiplesHom_ker_eq c,hc]
  let F := QuotientAddGroup.lift (AddSubgroup.zmultiples (n : ℤ)) f hker.symm.le
  have hF (k : ℤ) : F (k : IntCyclic n) = k • c := QuotientAddGroup.lift_mk _ _ _
  have hin (x : IntCyclic n) : F x ∈ killedBy RationalCircle n := by
    obtain ⟨k,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (n : ℤ)) x
    apply mem_killedBy.mpr
    change n • F (k : IntCyclic n) = 0
    rw [← map_nsmul]
    have he : n • (k : IntCyclic n) = 0 := by
      change n • QuotientAddGroup.mk' (AddSubgroup.zmultiples (n : ℤ)) k = 0
      rw [← map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨k,by change k * (n : ℤ) = n • k; rw [nsmul_eq_mul,mul_comm]⟩
    rw [he,map_zero]
  let f' := F.codRestrict _ hin
  refine AddEquiv.ofBijective f' ⟨?_,?_⟩
  · exact fun x y h => (QuotientAddGroup.injective_lift_iff _ _ _).mpr hker.symm (congrArg Subtype.val h)
  · intro y
    obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff (p:=(1:ℚ)) hn).mp (mem_killedBy.mp y.property)
    refine ⟨((m : ℤ) : IntCyclic n),Subtype.ext ?_⟩
    change F ((m : ℤ) : IntCyclic n) = y.val
    rw [hF,natCast_zsmul,← AddCircle.coe_nsmul]
    change (↑(m • (1 / (n : ℚ))) : RationalCircle) = y.val
    rw [nsmul_eq_mul,one_div,← div_eq_mul_inv]
    simpa only [mul_one] using hm

def killedSumEquiv {I : Type u} {A : Type v} [AddCommGroup A] (m : ℕ) :
    (⨁ _ : I, killedBy A m) ≃+ killedBy (I →₀ A) m := by
  classical
  let P : (⨁ _ : I, killedBy A m) →+ I →₀ A :=
    finsuppAddEquivDFinsupp.symm.toAddMonoidHom.comp (DirectSum.map (fun _ => (killedBy A m).subtype))
  have hP (x : (⨁ _ : I, killedBy A m)) (i : I) : P x i = (x i).val := by
    change (DFinsupp.toFinsupp (DirectSum.map (fun _ => (killedBy A m).subtype) x)) i = _
    rw [DFinsupp.toFinsupp_coe,DirectSum.map_apply]
    rfl
  have hin (x : (⨁ _ : I, killedBy A m)) : P x ∈ killedBy (I →₀ A) m := by
    apply mem_killedBy.mpr
    ext i
    rw [Finsupp.smul_apply,hP]
    exact mem_killedBy.mp (x i).property
  refine AddEquiv.ofBijective (P.codRestrict _ hin) ⟨?_,?_⟩
  · intro x y h
    have he : P x = P y := congrArg Subtype.val h
    apply DFinsupp.ext
    intro i
    exact Subtype.ext ((hP x i).symm.trans ((congrArg (fun z : I →₀ A => z i) he).trans (hP y i)))
  · intro v
    let g (x : A) : killedBy A m := if h : x ∈ killedBy A m then ⟨x,h⟩ else 0
    have hg0 : g 0 = 0 := by
      rw [show g 0 = ⟨0,(killedBy A m).zero_mem⟩ by unfold g; rw [dite_eq_left (killedBy A m).zero_mem]]
      rfl
    let x := (Finsupp.mapRange g hg0 v.val).toDFinsupp
    refine ⟨x,Subtype.ext ?_⟩
    change P x = v.val
    ext i
    rw [hP]
    change (g (v.val i)).val = v.val i
    have hi : v.val i ∈ killedBy A m := mem_killedBy.mpr (by
      have h := congrArg (fun z : I →₀ A => z i) (mem_killedBy.mp v.property)
      exact h)
    unfold g
    rw [dite_eq_left hi]

#print axioms circleCyclicEquiv
#print axioms killedSumEquiv
end
end IU.Root.Ch17.JointGroups
