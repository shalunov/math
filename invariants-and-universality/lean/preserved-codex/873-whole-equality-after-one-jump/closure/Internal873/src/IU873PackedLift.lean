import IU873Chart
/-! Local selection for the actual reindexed degree map. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

namespace Listing
variable {S : M.obj} (l : Listing M S)

theorem packedVectorV (a : M.obj) (h : RV A x) :
    V A (fun z => l.finiteVector a (x z)) := by
  apply vgraph (V.const _)
  apply V.degree
  apply joinV (RV.view ((V.const _).rd ((V.const _).rd (V.last _))))
  let j := Num.norm (V.last A)
  exact FnV.tape (t:=fun (z : Γ × M.obj) i => bit (x z.1) (pos l.m (asN M z.2) i))
    (bitV h.up.up ((offsetD l.m (Num.norm (V.last _))).add j.up))

theorem packedLift (ad : AD M) (a : M.obj) {K : M.obj}
    (h : Maps M (vectors M l.m.v) (degrees M) K) :
    ∃ G : M.obj, ∃ C E : Real M, Borel G C ∧ Small E ∧
    ∀ z y, ¬ AllOpen E z → Rel G z y → degree y = read M K (l.finiteVector a z) := by
  let P := fun w => ∃ z y : Real M,
    w = M.ordered z.v y.v ∧ degree y = read M K (l.finiteVector a z)
  have d : D (base M) P := by
    apply D.exR; apply D.exR
    let z := (RV.view (V.last (base M))).up
    let y := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (z.v.ord y.v)).and
      ((V.degree y).eq ((V.const K).rd (l.packedVectorV a z)))
  obtain ⟨R,t⟩ := sep (M.power (M.power (M.power M.omega))) d
  have u : Typed M R := by
    intro w v
    obtain ⟨z,y,e,_⟩ := ((t _).mp v).2
    exact ⟨z,y,e⟩
  have v : Total M R := by
    intro z
    obtain ⟨y,e⟩ := (mem_degrees _).mp (h.2 _ ((mem_vectors _ _).mpr (l.finite_maps a z)))
    exact ⟨y,(t _).mpr ⟨pair_bound ((M.power_spec _ _).mpr z.sub)
      ((M.power_spec _ _).mpr y.sub),z,y,rfl,e.symm⟩⟩
  obtain ⟨G,C,E,g,s,r⟩ := printed_local_selection_measure_821 M ad R u v
  refine ⟨G,C,E,g,s,fun z y a b => ?_⟩
  obtain ⟨i,j,f,o⟩ := ((t _).mp (r z y a b)).2
  obtain ⟨p,q⟩ := op_inj (M:=M) f
  rwa [Real.ext p,Real.ext q]

theorem packedOutput (ad : AD M) {I a H K : M.obj} (u : M.sub S I) (v : M.sub S M.omega)
    (f : l.Factors I a H K) :
    ∃ G : M.obj, ∃ C : Real M, Borel G C ∧
      Fair M (fun z => ∀ y, Rel G (l.packed z) y → degree y = output I a H z) := by
  obtain ⟨G,C,E,g,s,r⟩ := l.packedLift ad a f.1
  have t : Fair M fun z => ¬AllOpen E z := small_fair s fun _ => id
  refine ⟨G,C,g,fair_mono (fair_both ((l.packed_fair v _).mpr t) f.2) ?_⟩
  intro z h y e
  rw [r _ y h.1 e,h.2,l.restrict_eq u v]

end Listing
end IU873
