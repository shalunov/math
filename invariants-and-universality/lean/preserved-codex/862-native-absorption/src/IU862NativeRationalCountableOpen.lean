import IU862NativeRationalOpenContinuity

/-! Actual internal partial sums of all countable open covers. No
ambient countability or chosen external sequence is used. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500

def CutProjection (M : Model.{u}) :=
  InternalGraph M (ProdObj M (NumberCuts M) (NumberCuts M)) (First M)

theorem cutProjection_graph (M : Model.{u}) :
    GraphOn M (ProdObj M (NumberCuts M) (NumberCuts M)) (CutProjection M) (First M) :=
  internal_graph_spec (vFirst (V.root M))

theorem cutProjection_maps (M : Model.{u}) :
    Maps M (ProdObj M (NumberCuts M) (NumberCuts M)) (NumberCuts M) (CutProjection M) := by
  apply maps_of_graph (cutProjection_graph M)
  intro x hx
  obtain ⟨a,b,h,_,rfl⟩ := (prodObj_spec _ _ _).mp hx
  rwa [first_ord]

theorem cutProjection_read {a b : M.obj} (ha : M.mem a (NumberCuts M)) (hb : M.mem b (NumberCuts M)) :
    Apply2 M (CutProjection M) a b = a := by
  rw [Apply2,at_read (cutProjection_graph M) (pair_mem ha hb),first_ord]

theorem cut_additive_fold (M : Model.{u}) :
    ScalarProduct M (NumberCuts M) M.empty (CutProjection M) (CutOperator M false) := by
  let h := numerical_additive M
  refine ⟨h.zero_mem,cutProjection_maps M,h.maps,h.zero_add,h.add_zero,?_,?_⟩
  · intro a b c ha hb hc
    rw [cutProjection_read hb hc,cutProjection_read (additive_mem h ha hb) (additive_mem h ha hc)]
  · intro a b c ha hb hc
    rw [cutProjection_read ha hb,cutProjection_read (additive_mem h ha hc) (additive_mem h hb hc)]

def SumTo (M : Model.{u}) (G : M.obj) (n : N M) :=
  FoldProduct M (NumberCuts M) M.empty (CutOperator M false) G n

variable {Γ : Type u} {A : Ctx M Γ}

theorem vSumTo {G : Γ → M.obj} {n : Γ → N M} (dG : V A G) (dn : Num A n) :
    V A (fun t => SumTo M (G t) (n t)) := vFoldProduct _ _ _ dG dn

theorem sumTo_mem {G : M.obj} (g : Maps M M.omega (NumberCuts M) G) (n : N M) :
    M.mem (SumTo M G n) (NumberCuts M) := fold_mem (cut_additive_fold M) g n

theorem sumTo_zero {G : M.obj} (g : Maps M M.omega (NumberCuts M) G) : SumTo M G 0 = M.empty :=
  fold_zero (cut_additive_fold M) g

theorem sumTo_succ {G : M.obj} (g : Maps M M.omega (NumberCuts M) G) (n : N M) :
    SumTo M G (S n) = CutAdd M (SumTo M G n) (read M G n.v) :=
  (fold_succ (cut_additive_fold M) g n).trans
    (cutOperator_read false (sumTo_mem g n) (g.2 _ n.ok))

def SumBank (M : Model.{u}) (G : M.obj) :=
  InternalGraph M M.omega (fun j => SumTo M G (asN M j))

theorem sumBank_graph (G : M.obj) :
    GraphOn M M.omega (SumBank M G) (fun j => SumTo M G (asN M j)) :=
  internal_graph_spec (vSumTo (V.const G) (Num.norm (V.root M)))

theorem sumBank_read (G : M.obj) (n : N M) : read M (SumBank M G) n.v = SumTo M G n := by
  rw [at_read (sumBank_graph G) n.ok,asN_v]

def CountableCutSum (M : Model.{u}) (G : M.obj) := UnionValues M (SumBank M G)

theorem countableCutSum_mem {G : M.obj} (g : Maps M M.omega (NumberCuts M) G) :
    M.mem (CountableCutSum M G) (NumberCuts M) := by
  apply lowerCut_union
  intro n
  rw [sumBank_read]
  exact sumTo_mem g n

theorem countableCutSum_has (G q : M.obj) :
    M.mem q (CountableCutSum M G) ↔ ∃ n : N M, M.mem q (SumTo M G n) := by
  simp only [CountableCutSum,unionValues_spec,sumBank_read]

theorem openMassBank_maps {v G : M.obj} (w : Maps M (ClopenSpace M) (NumberCuts M) v) :
    Maps M M.omega (NumberCuts M) (OpenMassBank M v G) :=
  maps_of_graph (openMassBank_graph _ _) (fun _ _ => numeric_open_mem w)

theorem prefixUnion_open {G : M.obj} (g : ∀ i : N M, ModelOpen M (read M G i.v)) (n : N M) :
    ModelOpen M (PrefixUnion M G n) := by
  apply D.ind (r:=fun n => ModelOpen M (PrefixUnion M G n)) _ _ _ n
  · exact dModelOpen (vPrefixUnion (V.const G) (Num.norm (V.root M)))
  · rw [prefixUnion_zero]
    exact ⟨fun x h => (M.empty_spec x h).elim,tapeLocal_open (clopen_empty M).2.choose_spec⟩
  · intro j ih
    have k : PrefixUnion M G (S j) = TapeUnion M (PrefixUnion M G j) (read M G j.v) :=
      M.ext _ _ fun x => (prefixUnion_succ G j (g j).1 x).trans (tapeUnion_spec _ _ x).symm
    rw [k]
    exact tapeUnion_open ih (g j)

theorem prefixUnion_open_bound {v G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (g : ∀ i : N M, ModelOpen M (read M G i.v)) (n : N M) :
    M.sub (CanonicalOpenMass M v (PrefixUnion M G n)) (SumTo M (OpenMassBank M v G) n) := by
  apply D.ind (r:=fun n => M.sub (CanonicalOpenMass M v (PrefixUnion M G n))
      (SumTo M (OpenMassBank M v G) n)) _ _ _ n
  · let j := Num.norm (V.root M)
    exact dSub (vNumericOpenMass (V.const v) (vPrefixUnion (V.const G) j)) (vSumTo (V.const _) j)
  · rw [prefixUnion_zero,numeric_open_clopen w (clopen_empty M),w.2.1,sumTo_zero (openMassBank_maps w.1)]
    exact fun _ h => h
  · intro j ih
    have k : PrefixUnion M G (S j) = TapeUnion M (PrefixUnion M G j) (read M G j.v) :=
      M.ext _ _ fun x => (prefixUnion_succ G j (g j).1 x).trans (tapeUnion_spec _ _ x).symm
    rw [k,sumTo_succ (openMassBank_maps w.1),openMassBank_read]
    intro x a
    exact cut_add_mono (numeric_open_mem w.1) (numeric_open_mem w.1)
      (sumTo_mem (openMassBank_maps w.1) j) (numeric_open_mem w.1)
      ih (fun _ b => b) x (numeric_open_subadd w (prefixUnion_open g j) (g j) x a)

theorem numerical_open_countable_subadd {v E G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (g : ∀ i : N M, ModelOpen M (read M G i.v))
    (cover : ∀ x, M.mem x E → ∃ i : N M, M.mem x (read M G i.v)) :
    M.sub (CanonicalOpenMass M v E) (CountableCutSum M (OpenMassBank M v G)) := by
  intro a h
  obtain ⟨n,h⟩ := (open_content_has _ _ _).mp h
  let K := OpenTile M E n
  have hk := openTile_clopen E n
  obtain ⟨j,jc⟩ := compact_countable_open_cover (tapeLocal_closed hk.2.choose_spec)
    (fun i => (g i).2) (fun x hx => cover x.v (openTile_sub E n _ hx))
  have sub : M.sub K (PrefixUnion M G j) := by
    intro x hx
    have xc := hk.1 x hx
    obtain ⟨r,rfl⟩ := (C_spec _).mp xc
    exact (prefixUnion_spec _ _ _).mpr ⟨xc,jc r hx⟩
  apply (countableCutSum_has _ _).mpr
  refine ⟨j,prefixUnion_open_bound w g j a (numeric_open_mono w sub a ?_)⟩
  rwa [numeric_open_clopen w hk]

end IU862.Native.Arithmetic
end
