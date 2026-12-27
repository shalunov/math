import IU881RiseTail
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
variable {W P Q : Real M → M.obj}

variable {J : N M → Real M → M.obj}

def riseIntegrals (J : N M → Real M → M.obj) (E : M.obj) (n : N M) :=
  railIntegral (J n) (observedMass d) E

theorem rise_integral_table (c : RisingRails M J W) (u : M.mem E (ActualBorel M)) :
    wordTable M (NumberCuts M) (riseIntegrals d J E) := by
  have i := Num.norm (V.root M)
  apply word_table
  · exact railIntegralV (H:=fun t => J (asN M t)) (observedMass d) (V.const E)
      (c.code i.up.up.up (RV.view (V.last _)))
  exact fun n => rail_cut (c.part n).r (observed_finite d) u

/-- Monotone convergence at the observed law with model-coded sums.
The mesh estimate is made on the original raw probability. -/
theorem rise_integral (c : RisingRails M J W) (u : M.mem E (ActualBorel M)) :
    Increasing M (wordGraph M (riseIntegrals d J E)) ∧
    CutSup M (NumberCuts M) (wordGraph M (riseIntegrals d J E))
      (railIntegral W (observedMass d) E) ∧
    ∀ t, M.mem t (railIntegral W (observedMass d) E) ↔
      ∃ n, M.mem t (railIntegral (J n) (observedMass d) E) := by
  have a := rise_integral_table d c u
  have v := rail_cut c.top.r (observed_finite d) u
  have r : M.mem (UnionValues M (wordGraph M (riseIntegrals d J E))) (NumberCuts M) :=
    lowerCut_union (fun i => a.1.2 _ i.ok)
  have e : railIntegral W (observedMass d) E = UnionValues M (wordGraph M (riseIntegrals d J E)) := by
    apply eqSub
    · apply mesh_close v r
      intro m
      obtain ⟨i,k⟩ := rise_upper d c u m
      have z := rail_cut (c.part i).r (observed_finite d) u
      apply subChain k
      apply cut_add_mono z (mesh_mem m) r (mesh_mem m) _ (subId _)
      intro t h
      exact (unionValues_spec _ _).mpr ⟨i,by rw [a.2]; exact h⟩
    intro t h
    obtain ⟨i,k⟩ := (unionValues_spec _ _).mp h
    rw [a.2] at k
    exact rise_lower d c u i _ k
  rw [e]
  refine ⟨?_,cutSup_of_union r,?_⟩
  · intro i j l
    rw [a.2,a.2]
    exact rail_order (c.part i) (c.part j) (observed_finite d) u (fun z _ => c.inc i j l z)
  intro t
  exact (unionValues_spec _ _).trans (exists_congr fun i => by rw [a.2]; rfl)

end IU881.Freeze
