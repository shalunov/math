module
public import SKArrayLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

def oldPanel (x : ReplicaPanel (m+1)) : ReplicaPanel m :=
  fun z => x (z.1.castSucc,z.2.castSucc)

def ggPanel (e : Fin m) (F : ReplicaPanel m → ℝ) (p : ℕ) (x : ReplicaPanel (m+1)) :=
  F (oldPanel x) * ((∑ i ∈ Finset.univ.erase e, ((x (e.castSucc,i.castSucc)).val)^p) -
    m * ((x (e.castSucc,Fin.last m)).val)^p)

theorem gg_panel_cont (e : Fin m) {F : ReplicaPanel m → ℝ} (h : Continuous F) (p : ℕ) :
    Continuous (ggPanel e F p) := by
  unfold ggPanel oldPanel
  fun_prop

theorem last_iid {P : Type} [MeasurableSpace P] (μ : Measure P) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (fun x : Fin (m+1) → P => (x (Fin.last m),fun j : Fin m => x j.castSucc))
      (iidPaths μ (m+1)) (μ.prod (iidPaths μ m)) := by
  have l := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) (Fin.last m)
  have r : (fun x : Fin (m+1) → P => (x (Fin.last m),fun j : Fin m => x j.castSucc)) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => P) (Fin.last m)) := by
    funext x
    change (_,_) = (x (Fin.last m),fun j => x ((Fin.last m).succAbove j))
    rw [Fin.succAbove_last]
  rw [r]
  exact l

theorem off_panel (β : ℝ) (e : Fin m) {F : ReplicaPanel m → ℝ} (h : Continuous F) (p : ℕ)
    (μ : Measure (History n)) [IsProbabilityMeasure μ] :
    offIntegral β p e (fun x => F (overlapPanel β x)) μ =
    ∫ x, ggPanel e F p (overlapPanel β x) ∂iidPaths μ (m+1) := by
  let A := fun x : Fin m → History n =>
    ∑ i ∈ Finset.univ.erase e, staticCoord β (x e,x i)^p
  let g := fun z : History n × (Fin m → History n) =>
    F (overlapPanel β z.2) * (A z.2 - m * staticCoord β (z.2 e,z.1)^p)
  have mg : Measurable g := by
    unfold g A
    refine ((h.measurable.comp (overlap_panel_meas β m n)).comp measurable_snd).mul
      ((Finset.measurable_fun_sum _ (fun i _ => ?_)).sub (measurable_const.mul ?_))
    · exact (static_pow_tame β n p).1.comp (f:=fun z : History n × (Fin m → History n) =>
        (z.2 e,z.2 i)) (by fun_prop)
    exact (static_pow_tame β n p).1.comp
      (f:=fun z : History n × (Fin m → History n) => (z.2 e,z.1)) (by fun_prop)
  have j : Integrable g (μ.prod (iidPaths μ m)) := by
    have r := last_iid μ m
    rw [← r.map_eq,integrable_map_measure mg.aestronglyMeasurable r.measurable.aemeasurable]
    exact tame_int (pair_tame (r:=overlapPanel (n:=n) (m:=m+1) β)
      (compact_tame (gg_panel_cont e h p)) (overlap_panel_meas ..))
  have w := sampled_integral (last_iid μ m) mg
  refine Eq.trans ?_ w.symm
  rw [integral_prod_symm _ j]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [g,A]
  rw [integral_const_mul,integral_sub (integrable_const _)
    ((tame_int (tame_row (static_pow_tame β n p) (x e))).const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]

-- REPORTS
end SK
end
end
#check SK.gg_panel_cont
#print axioms SK.gg_panel_cont
#check SK.last_iid
#print axioms SK.last_iid
#check SK.off_panel
#print axioms SK.off_panel
