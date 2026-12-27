import IU881KernelNames
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}

def nameWeights (y : Real M) :=
  graphOn M (WeightDomain M) (fun z =>
    historyQ d (Cyl (view M (IU882.Second M z)) (asN M (IU882.First M z))) y)

theorem weightCode (v : RV A y) (u : V A f) :
    V A (fun t => historyQ d (Cyl (view M (IU882.Second M (f t)))
      (asN M (IU882.First M (f t)))) (y t)) :=
  historyV d (cylD (RV.view (IU882.vSecond u)) (Num.norm (IU882.vFirst u))) v

theorem nameWeightsV (v : RV A y) : V A (fun t => nameWeights d (y t)) :=
  vgraph (V.const _) (weightCode d v.up (V.last _))

theorem weights_map (y : Real M) :
    Maps M (WeightDomain M) (NumberCuts M) (nameWeights d y) :=
  maps_graph (weightCode d (RV.const y) (V.root M)) (fun _ _ => history_cut d _ _)

theorem weights_read (y : Real M) (n : N M) (x : Real M) :
    read M (nameWeights d y) (M.ordered n.v x.v) = historyQ d (Cyl x n) y := by
  have c : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  rw [nameWeights,WeightDomain,rd_graph (weightCode d (RV.const y) (V.root M)) (IU862.Native.pair_mem n.ok c),
    IU882.first_ord,IU882.second_ord,view_eq,asN_v]

theorem child_word (x : Real M) (n : N M) (h : b = 0 ∨ b = 1) :
    Cyl (ChildTape M x n b) (S n) = extend (Cyl x n) b := by
  have a : bool b = b := by
    rcases h with rfl|rfl
    · exact ite_eq_left rfl
    exact ite_eq_right nz
  rw [cyl_extend,child_tape_bit,ite_eq_left rfl,a,← cyl_eq (child_tape_prefix x n b)]

theorem weights_projective (s : historySets d) {z : Real M} (u : M.mem z.v (kernelNames d)) :
    ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) (nameWeights d z) := by
  obtain ⟨v,g⟩ := (names_mem d z).mp u
  refine ⟨weights_map d z,fun x => ?_,fun n x y h => ?_,fun n x => ?_⟩
  · have w : Cyl x 0 = emptyWord M := cyl_eq fun i t => (lt0 i t).elim
    rw [weights_read,w,g]
  · rw [weights_read,weights_read,cyl_eq h]
  rw [weights_read,weights_read,weights_read,child_word _ _ (.inl rfl),child_word _ _ (.inr rfl),
    cutOperator_read false (history_cut d _ _) (history_cut d _ _)]
  exact (s.2.2.2.2.1 z v n (Cyl x n) ⟨x,rfl⟩).1

end IU881.Freeze
