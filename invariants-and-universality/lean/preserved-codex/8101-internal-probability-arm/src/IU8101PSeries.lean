import IU8101PLevels
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm I : M.obj} {F f : M.obj → M.obj}

theorem levels_sumTo (u : Internal M F)
    (m : ∀ x : Pt M (Part M X I), IU882.Maps M M.omega (NumberCuts M) (F x.val))
    (b : ∀ i : N M, Levels (piChart M X Dm I) (fun z => read M (F z) i.v)) (n : N M) :
    Levels (piChart M X Dm I) (fun z => SumTo M (F z) n) := by
  let P := fun i : N M => Levels (piChart M X Dm I) (fun z => SumTo M (F z) i)
  have d : D (base M) (fun z => P (asN M z)) := by
    apply levelsD
    exact vSumTo (u (V.last _)) (Num.norm (V.root M)).up.up.up.up
  have z : P 0 := (levels_const _ M.empty).equal (fun x => (sumTo_zero (m x)).symm)
  have s (i : N M) (ih : P i) : P (S i) := by
    have a := Levels.add ih (b i) (fun h => vSumTo (u h) (Num.const i))
      (fun h => (u h).rd (V.const _)) (fun x => sumTo_mem (m x) _) (fun x => (m x).2 _ i.ok)
    exact a.equal (fun x => (sumTo_succ (m x) i).symm)
  exact D.ind (r:=P) d z s n

theorem levels_series (u : Internal M F)
    (m : ∀ x : Pt M (Part M X I), IU882.Maps M M.omega (NumberCuts M) (F x.val))
    (b : ∀ i : N M, Levels (piChart M X Dm I) (fun z => read M (F z) i.v))
    (v : Internal M f) (e : ∀ x : Pt M (Part M X I), f x.val = CountableCutSum M (F x.val)) :
    Levels (piChart M X Dm I) f := by
  intro i
  have h : Test (piChart M X Dm I) (fun z => ∃ n : N M, M.mem i.v (SumTo M (F z) n)) :=
    test_ex (fun n w => (V.const _).mem (vSumTo (u w) n))
      (fun n => (levels_sumTo u m b n).atLevel (fun w => vSumTo (u w) (Num.const _)) i)
  apply Test.borel (P:=fun z => M.mem i.v (f z))
  apply h.on_chart ((V.const _).mem (v (V.root M)))
  intro x
  change Pt M (Part M X I) at x
  change (∃ n : N M, M.mem i.v (SumTo M (F x.val) n)) ↔ M.mem i.v (f x.val)
  rw [e,countableCutSum_has]

theorem levels_positive {B : Chart M} (u : Internal M f) (l : Levels B f)
    (c : ∀ x : B.X, M.mem (f (B.addr x)) (NumberCuts M)) :
    Test B (fun z => PositiveCut M (f z)) := by
  have b : Test B (fun z => ∃ i : N M, M.mem i.v (f z)) :=
    test_ex (fun i w => i.v.mem (u w)) (fun i => l.atLevel u i)
  apply b.on_chart
  · apply D.ex
    exact (V.last _).mem (u (V.root M).up)
  intro x
  exact ⟨fun ⟨i,h⟩ => ⟨_,h⟩,fun ⟨y,h⟩ => ⟨⟨y,as_num (c x) h⟩,h⟩⟩

theorem vValues (μ : M.obj) {G : Γ → M.obj} (v : V A G) :
    V A (fun t => Values M μ (G t)) := by
  have e (g : M.obj) : Values M μ g = tab M M.omega (fun i => read M μ (read M g i)) := by
    have h := tab_spec M.omega ((V.const μ).rd ((V.const g).rd (V.root M)))
    exact graphOn_eq (internal_graph_spec ((V.const μ).rd ((V.const g).rd (V.root M))))
      h.1 (fun i hi => (h.2 i hi).symm)
  simp only [e]
  exact vTab (V.const _) ((V.const _).rd (v.up.up.up.rd (V.last _)))

end IU8101.FO.Probability
