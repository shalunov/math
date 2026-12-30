import SharpActualEMBoundedTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v W Q D F T R I Z Y w : V.obj}
  {G : SharpEMDecoder V} {H : V.obj → Prop}
  {σ τ L M : V.obj}
variable {u : V.obj}

/-- Transport the *same sets* to any other adherent cap above k. No
prescribed candidate class or membership in it is used in this lemma. -/
theorem SharpEMBoundedTest.transport (test : SharpEMBoundedTest G A γ k v I Z)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (hv : sharpEMAdherent V H v) (hu : sharpEMAdherent V H u) (ku : V.mem k u) :
    SharpEMBoundedTest G A γ k u I Z := by
  have lim : ∀ i, sharpEMAdherent V H i → ¬ ∃ z, V.mem z i ∧ i = V.succ z :=
    fun _ p => p.elim (sharp_actual_em_forcing_tail_limit ag tail) sharp_actual_em_accum_limit
  have ou : V.Ordinal u := hu.elim (fun h => (tail.ord _ h).1) (fun h => h.1)
  obtain ⟨_,_,_,_,_,R,f,rk,read,steps⟩ := test.data
  obtain ⟨_,_,_,_,_,g⟩ := sharp_actual_em_cut_at A ou
  obtain ⟨S,sk⟩ := sharp_actual_em_local_ranks G g
  obtain ⟨ρ,dep⟩ := sharp_actual_em_depth G og ag tail
  have ov := f.1.1
  have vk := ov.1 _ test.above
  have uk := ou.1 _ ku
  refine ⟨test.bound,ku,_,_,_,_,_,S,g,sk,?_,?_⟩
  · intro i
    rw [read]
    refine and_congr_right fun ik => and_congr Iff.rfl (forall_congr' fun c => ?_)
    refine imp_congr_right fun ci => ?_
    have ck := test.bound.ord.1 _ ik _ ci
    rw [rk.agree dep og tail f (lim _ hv) (dep.adherent ov hv) (vk _ ck),
      sk.agree dep og tail g (lim _ hu) (dep.adherent ou hu) (uk _ ck)]
  · intro Y
    rw [steps]
    refine and_congr_right fun sub => ?_
    exact sharp_actual_em_adherent_step G og ag tail hv hu f g
      (fun i iy => vk _ ((read _).mp (sub _ iy)).1)
      (fun i iy => uk _ ((read _).mp (sub _ iy)).1)

end IU13B2.Dyadic.InternalTree.Loom
