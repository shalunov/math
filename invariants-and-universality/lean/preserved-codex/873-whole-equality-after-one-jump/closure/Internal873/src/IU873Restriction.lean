import IU873Join
/-! Restriction and reindexing use a bijection of the actual finite support.
The output function on the smaller tuple, if one exists, is still an
internal degree map. No choice on the quotient is used here. -/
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

def restrictVec (v : M.obj) :=
  graphOn M l.m.v (fun r => read M v (read M l.graph r))

theorem restrict_read (v : M.obj) {r : N M} (h : r < l.m) :
    read M (l.restrictVec v) r.v = read M v (read M l.graph r.v) :=
  rd_graph ((V.const v).rd ((V.const l.graph).rd (V.root M))) h

theorem restrict_maps {I Y v : M.obj} (u : M.sub S I) (d : Maps M I Y v) :
    Maps M l.m.v Y (l.restrictVec v) :=
  maps_graph ((V.const v).rd ((V.const l.graph).rd (V.root M)))
    fun _ t => d.2 _ (u _ (l.maps.2 _ t))

theorem restrict_lists {I a : M.obj} (u : M.sub S I) (d : lists M I a) :
    lists M l.m.v (l.restrictVec a) := ⟨.inr l.m.ok,l.restrict_maps u d.2⟩

def readRow (z : Real M) (r : N M) := tape (fun i => bit z (pos l.m r i))

theorem readRow_bit (z : Real M) (r i : N M) :
    bit (l.readRow z r) i = bit z (pos l.m r i) := by
  have c := ((Computes.self (bitIn z)).ap (comp_pos _ l.m r)).1
  rw [readRow,c.bit_tape,bit_bool]

theorem unpack (z : Real M) {r : N M} (h : r < l.m) :
    l.readRow (l.packed z) r = IU881.row M z (l.index r) := by
  apply Real.by_bit
  intro j
  rw [readRow_bit,l.packed_row _ h,row_sample,Slots.sample_bit];rfl

def finiteVector (a : M.obj) (z : Real M) :=
  graphOn M l.m.v fun j => degree (join (view M (read M a (read M l.graph j)))
    (l.readRow z (asN M j)))

theorem readRowV (z : Real M) (r : Num A i) : RV A (fun x => l.readRow z (i x)) :=
  FnV.tape (t:=fun x j => bit z (pos l.m (i x) j))
    (bitV (RV.const z) ((offsetD l.m (Num.norm (V.last _))).add r.up))

theorem finiteVectorD (a : M.obj) (z : Real M) :
    V (base M) fun j => degree (join (view M (read M a (read M l.graph j)))
      (l.readRow z (asN M j))) :=
  V.degree (joinV (RV.view ((V.const _).rd ((V.const _).rd (V.root _))))
    (l.readRowV z (Num.norm (V.root M))))

theorem finite_maps (a : M.obj) (z : Real M) :
    Maps M l.m.v (degrees M) (l.finiteVector a z) :=
  maps_graph (l.finiteVectorD a z) fun _ _ => in_degrees _

theorem restrict_eq {I : M.obj} (u : M.sub S I) (v : M.sub S M.omega)
    (a : M.obj) (z : Real M) :
    l.restrictVec (vector M I a z) = l.finiteVector a (l.packed z) := by
  apply maps_ext (l.restrict_maps u (vector_maps _ _ _)) (l.finite_maps _ _)
  intro x t
  let r : N M := ⟨x,nat_sub l.m _ t⟩
  have h : r < l.m := t
  change read M _ r.v = read M _ r.v
  unfold finiteVector
  rw [l.restrict_read _ h,rd_graph (l.finiteVectorD _ _) h,asN_v,l.unpack z h,
    ← l.index_val v h,vector_get _ _ (u _ (l.index_mem v h)),asN_v]

/-- Exact factor-through-subtuple predicate. -/
def Factors (I a H K : M.obj) :=
  Maps M (vectors M l.m.v) (degrees M) K ∧
  Fair M (fun z => output I a H z = read M K (l.restrictVec (vector M I a z)))

theorem factor_test {I a H K : M.obj} (u : M.sub S I) (v : M.sub S M.omega)
    (d : l.Factors I a H K) (P : M.obj → Prop) :
    Fair M (fun z => P (output I a H z)) ↔
    Fair M (fun r => P (read M K (l.finiteVector a r))) := by
  rw [← l.packed_fair v (fun r => P (read M K (l.finiteVector a r)))]
  simp only [← l.restrict_eq u v]
  exact ⟨fun h => fair_mono (fair_both h d.2) fun _ t => t.2 ▸ t.1,
    fun h => fair_mono (fair_both h d.2) fun _ t => t.2.symm ▸ t.1⟩

theorem factor_law {I a H K : M.obj} {b : Real M} (u : M.sub S I)
    (v : M.sub S M.omega) (d : l.Factors I a H K) (h : ImageLaw I a H b)
    (B : M.obj) (t : M.sub B (degrees M)) :
    Fair M (fun r => M.mem (read M K (l.finiteVector a r)) B) ↔ M.mem B (translated b) := by
  rw [← l.factor_test u v d (fun y => M.mem y B),← h.2 B t,mem_image]

end Listing
end IU873
