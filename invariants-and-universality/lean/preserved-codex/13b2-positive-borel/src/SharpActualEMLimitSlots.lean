import SharpActualEMLimitCodes
import SharpActualEMSlotEdges
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U a X Y Z P K : V.obj} {v : Nat → V.obj}

/-- A subset of Y given by an ordinary slot definition over Y is
literally an element of its next marked stage. -/
theorem sharp_actual_em_step_slot (step : sharpMarkedDefBase V A Y Z)
    (xy : V.sub X Y) (d : emSlotDef V Y Y X) : V.mem X Z := by
  obtain ⟨w,p,wy,read⟩ := d
  obtain ⟨R,rz,r⟩ := sharp_actual_em_step_def_row step w wy p
  have eq : R = X := V.laws.ext _ _ fun z => (r z).trans
    ⟨fun h => (read z h.1).mpr h.2,fun h => ⟨xy _ h,(read _ (xy _ h)).mp h⟩⟩
  exact eq ▸ rz

/-- First collect all padded codes over the one common testing stage.
Two more successors contain every pair needed by the eight relations.
The next ordinary rows then collect the actual eight graphs. -/
theorem sharp_actual_em_limit_slots (oa : V.Ordinal a)
    (lim : ¬ ∃ i, V.mem i a ∧ a = V.succ i)
    (level : relativeLast V (sharpMarkedDefBase V A) a U)
    (wu : V.mem V.omega U) (au : V.mem A U)
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P (v 0))
    (G : SharpEMGrammarAt V A v K) : ∀ n, V.mem (v n) U := by
  obtain ⟨F,hist,last⟩ := level
  have tr {i W} (ia : V.mem i a) (iw : V.atPair F i W) :=
    (sharp_actual_em_history_stages oa hist i ((V.mem_succ _ _).mpr (.inl ia)) W iw).1
  obtain ⟨i,B,ia,ib,wb,children,masks,cb⟩ :=
    sharp_actual_em_limit_codes oa lim hist last wu p stock
  have tb := tr ia ib
  have d := sharp_actual_em_padded_stock_def tb (H := B) (fun _ h => h)
    wb (tb _ wb) children masks p stock
  obtain ⟨J,ja,jj,bj,ju⟩ := sharp_actual_em_limit_next oa lim hist last ia ib
  have cj := sharp_actual_em_step_slot bj cb d
  have wj := sharp_em_marked_def_base_contains_transitive bj tb _ wb
  obtain ⟨k,L,ka,kl,jl,pairs⟩ := sharp_actual_em_limit_pairs oa lim hist last ja jj
  obtain ⟨_,_,_,step,sub⟩ := sharp_actual_em_limit_next oa lim hist last ka kl
  have tl := tr ka kl
  have wl := jl _ wj
  have cl := jl _ cj
  have ol := tl _ wl
  have edge {D R : V.obj} {Q : V.obj → V.obj → Prop}
      (dj : V.mem D J) (rel : V.Rel (v 0) D R Q)
      (defn : emSlotDef V L L R) : V.mem R U := by
    apply sub
    refine sharp_actual_em_step_slot step ?_ defn
    intro z zr
    obtain ⟨c,b,cc,bd,rfl⟩ := rel.1 _ zr
    exact pairs _ _ (tr ja jj _ cj _ cc) (tr ja jj _ dj _ bd)
  have atom {n : Nat} {R : V.obj}
      (r : V.Rel (v 0) V.omega R (sharpRootRead V (sharpTag V n))) : V.mem R U :=
    edge wj r (sharp_actual_em_padded_atom_def tl (fun _ h => h) wl ol cl n r)
  have child {n : Nat} {R : V.obj}
      (r : V.Rel (v 0) (v 0) R (sharpChildRead V (sharpTag V n))) : V.mem R U :=
    edge cj r (sharp_actual_em_padded_child_def tl (fun _ h => h) ol cl n r)
  have eu := ju _ (tr ja jj _ wj _ V.laws.infinity.1.1)
  intro n
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|n
  · exact ju _ cj
  · exact G.omega.symm ▸ wu
  · exact G.zero.symm ▸ eu
  · exact atom G.el
  · exact atom G.er
  · exact atom G.ml
  · exact atom G.mr
  · exact atom G.mk
  · exact G.marked.symm ▸ au
  · exact child G.fl
  · exact child G.fr
  · exact child G.body
  · rw [G.tail]
    exact eu

end IU13B2.Dyadic.InternalTree.Loom
