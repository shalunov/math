import IU8101PReciprocal
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {G H T : M.obj}

theorem partial_le (g : IU882.Maps M M.omega (NumberCuts M) G) (i n : N M) :
    i ≤ n → M.sub (SumTo M G i) (SumTo M G n) := by
  apply D.ind (r:= fun k => i ≤ k → M.sub (SumTo M G i) (SumTo M G k)) _ _ _ n
  · unfold Sets.sub
    apply D.imp ((Num.const i).le (Num.norm (V.root M)))
    apply D.all
    exact ((V.last _).mem (V.const _)).imp ((V.last _).mem
      (vSumTo (V.const _) (Num.norm (V.root M).up)))
  · rintro (rfl|e)
    · exact fun _ x => x
    exact (lt0 _ e).elim
  intro k ih u
  rcases u with eq|y
  · rw [eq]
    exact fun _ x => x
  rw [sumTo_succ g]
  exact fun _ x => cut_add_increasing (sumTo_mem g k) (g.2 _ k.ok) _ (ih (ltS.mp y) _ x)

theorem add_series (g : IU882.Maps M M.omega (NumberCuts M) G)
    (h : IU882.Maps M M.omega (NumberCuts M) H) (t : IU882.Maps M M.omega (NumberCuts M) T)
    (w : ∀ i : N M, read M T i.v = CutAdd M (read M G i.v) (read M H i.v)) :
    CountableCutSum M T = CutAdd M (CountableCutSum M G) (CountableCutSum M H) := by
  have e (n : N M) : SumTo M T n = CutAdd M (SumTo M G n) (SumTo M H n) := by
    apply D.ind (r:=fun k => SumTo M T k = CutAdd M (SumTo M G k) (SumTo M H k)) _ _ _ n
    · let j := Num.norm (V.root M)
      exact (vSumTo (V.const T) j).eq (vCutOp false (vSumTo (V.const _) j) (vSumTo (V.const _) j))
    · rw [sumTo_zero t,sumTo_zero g,sumTo_zero h,cut_add_zero (numerical_zero M)]
    intro i ih
    rw [sumTo_succ t,sumTo_succ g,sumTo_succ h,ih,w,
      cut_add_rotate_four (sumTo_mem g i) (sumTo_mem h i) (g.2 _ i.ok) (h.2 _ i.ok)]
  have b : M.sub (CutAdd M (CountableCutSum M G) (CountableCutSum M H)) (CountableCutSum M T) := by
    apply cut_add_countable_upper g (countableCutSum_mem h)
    intro i
    rw [cutAdd_comm (sumTo_mem g i) (countableCutSum_mem h)]
    apply cut_add_countable_upper h (sumTo_mem g i)
    intro j
    rw [cutAdd_comm (sumTo_mem h j) (sumTo_mem g i)]
    intro x u
    apply (countableCutSum_has _ _).mpr
    refine ⟨plus i j,?_⟩
    rw [e]
    exact cut_add_mono (sumTo_mem g i) (sumTo_mem h j) (sumTo_mem g _) (sumTo_mem h _)
      (partial_le g _ _ (leP _ _)) (partial_le h _ _ (leQ _ _)) x u
  apply M.ext
  intro x
  refine ⟨fun u => ?_,b x⟩
  obtain ⟨i,l⟩ := (countableCutSum_has _ _).mp u
  rw [e] at l
  exact cut_add_mono (sumTo_mem g i) (sumTo_mem h i) (countableCutSum_mem g) (countableCutSum_mem h)
    (fun _ r => (countableCutSum_has _ _).mpr ⟨i,r⟩) (fun _ r => (countableCutSum_has _ _).mpr ⟨i,r⟩) x l

def Trim (M : Model.{u}) (G U : M.obj) :=
  tab M M.omega fun i => TapeMeet M (read M G i) U

theorem trim_spec (G U : M.obj) : On M M.omega (Trim M G U) ∧
    ∀ i : N M, read M (Trim M G U) i.v = TapeMeet M (read M G i.v) U :=
  let r := tab_spec M.omega (vTapeMeet ((V.const G).rd (V.root M)) (V.const U))
  ⟨r.1,fun i => r.2 _ i.ok⟩

theorem scaled_trim {B : Chart M} {μ U Z c : M.obj} (m : ChartLaw B μ) (u : Event B U)
    (a : M.mem c (NumberCuts M)) (g : ∀ i : N M, Event B (read M G i.v))
    (z : Event B Z) (d : DisjointRoster M G) (j : Joins M G Z) :
    ∃ L, IU882.Maps M M.omega (NumberCuts M) L ∧
      (∀ i : N M, read M L i.v = CutMul M c (read M μ (TapeMeet M (read M G i.v) U))) ∧
      CountableCutSum M L = CutMul M c (read M μ (TapeMeet M Z U)) := by
  have r := trim_spec G U
  have y (i : N M) : Event B (read M (Trim M G U) i.v) := by rw [r.2];exact event_meet (g i) u
  have l : read M μ (TapeMeet M Z U) = CountableCutSum M (Values M μ (Trim M G U)) := by
    apply m.sum _ _ r.1 y (event_meet z u)
    · intro i k e x hx
      rw [r.2,r.2,tapeMeet_spec,tapeMeet_spec] at hx
      exact d i k e _ ⟨hx.1.1,hx.2.1⟩
    intro x
    simp only [tapeMeet_spec,r.2,j x]
    exact ⟨fun ⟨⟨i,b⟩,e⟩ => ⟨i,b,e⟩,fun ⟨i,b,e⟩ => ⟨⟨i,b⟩,e⟩⟩
  let F := Values M μ (Trim M G U)
  have v : IU882.Maps M M.omega (NumberCuts M) F := by
    apply maps_of_graph (internal_graph_spec ((V.const μ).rd ((V.const (Trim M G U)).rd (V.root M))))
    exact fun i h => m.cuts _ (y ⟨i,h⟩)
  let L := tab M M.omega fun i => CutMul M c (read M F i)
  have b := tab_spec M.omega (vCutOp true (V.const c) ((V.const F).rd (V.root M)))
  have e : IU882.Maps M M.omega (NumberCuts M) L := ⟨b.1,fun i hi => by
    unfold L;rw [b.2 i hi];exact cutMul_mem a (v.2 _ hi)⟩
  refine ⟨L,e,fun i => ?_,by rw [l];exact countable_cut_sum_scale v e a (fun i => b.2 _ i.ok)⟩
  unfold L
  rw [b.2 _ i.ok]
  unfold F
  rw [values_read,r.2]

end IU8101.FO.Probability
