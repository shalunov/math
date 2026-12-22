module
public import SlabSurvivor14
public import ECCountSourcePair16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative.Slab
variable {K T I:Type*}[Field K][CommRing T][Algebra K T]
theorem stable_sum_unit {p:T}(δ:Derivation K T T)(dp:p∣δ p)
    (s:Finset I)(c:I→K)(v:I→T)(sn:s.Nonempty)(di:InjOn c (s:Set I))
    (un:∀i∈s,IsUnit (v i))(ev:∀i∈s,δ (v i)=c i • v i)(div:p∣∑i∈s,v i):IsUnit p:=by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty=>simp at sn
  | @insert a s no ih=>
    rcases s.eq_empty_or_nonempty with rfl|live
    · simpa using isUnit_of_dvd_unit (by simpa using div : p∣v a) (un a (Finset.mem_insert_self ..))
    let g:=v a+∑i∈s,v i
    have pg:p∣g:=by simpa only [g,Finset.sum_insert no] using div
    have dg:p∣δ g:=by
      obtain ⟨h,e⟩:=pg;rw [e,Derivation.leibniz,smul_eq_mul,smul_eq_mul];exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right dp _)
    let w:=fun i=>(c i-c a) • v i
    have eq:δ g - c a • g=∑i∈s,w i:=by
      simp only [g,map_add,map_sum,ev a (Finset.mem_insert_self ..),smul_add,add_sub_add_left_eq_sub,Finset.smul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl;intro i hi;rw [ev i (Finset.mem_insert_of_mem hi)];exact (sub_smul ..).symm
    have gw:p∣∑i∈s,w i:=by rw [←eq,Algebra.smul_def];exact dvd_sub dg (dvd_mul_of_dvd_right pg _)
    apply ih w live (fun i hi j hj=>di (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj)) _ _ gw
    · intro i hi
      have nz:c i≠c a:=fun e=>no ((di (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self ..) e) ▸ hi)
      change IsUnit ((c i-c a) • v i);rw [Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr nz)).map _).mul (un i (Finset.mem_insert_of_mem hi))
    · intro i hi;rw [show w i=(c i-c a) • v i from rfl,Derivation.map_smul,ev i (Finset.mem_insert_of_mem hi),smul_comm]
theorem vertical_conormal [CharZero K]{k:ℕ}(F:LaurentRing K k)(fn:F≠0)(non:¬IsUnit F):
    ∃wt:(Fin k→ℤ)→+K,¬F∣euler wt F:=by
  obtain ⟨wt,sep⟩:=exists_weight (K:=K) F.coeff.support
  refine ⟨wt,fun dv=>non ?_⟩
  apply stable_sum_unit (euler wt) dv F.coeff.support wt (fun i=>single i (F.coeff i)) _ sep
    (fun i hi=>unit_single' _ (Finsupp.mem_support_iff.mp hi)) (fun i _=>euler_single_smul ..)
  · change F∣F.coeff.sum single;rw [sum_coeff_single]
  · apply Finset.nonempty_iff_ne_empty.mpr;intro z;apply fn
    exact AddMonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp z)
end EAC.ResultI.Weighted15.Block16
end
