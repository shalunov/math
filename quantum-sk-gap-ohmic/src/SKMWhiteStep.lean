module
public import SKMMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}

def windSplit (m l : ℕ) : Wind m l ⊕ Finset (Fin m) → Wind m (l+1) :=
  Sum.elim (fun p => (p.1.castSucc,p.2)) (fun S => (Fin.last l,S))

theorem wind_split_inj (m l : ℕ) : Function.Injective (windSplit m l) := by
  intro a b
  cases a <;> cases b <;> simp [windSplit,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]
  exact fun h g => Prod.ext h g
  
theorem white_level (m l : ℕ) :
    MeasurePreserving (fun g : Wind m (l+1) → ℝ =>
      ((fun z : Wind m l => g (z.1.castSucc,z.2)),fun y => g (Fin.last l,y)))
      (white _) ((white _).prod (white _)) :=
  (white_pair ..).comp (white_crop (wind_split_inj ..))

theorem white_distinct {I J : Type} [Fintype J] (S : Finset I) {a : I → J}
    (i : Set.InjOn a S) (f : I → ℝ → ℝ) (h : ∀ u, Measurable (f u)) :
    (∫ g, ∏ u ∈ S, f u (g (a u)) ∂white J) =
      ∏ u ∈ S, ∫ z, f u z ∂gaussianReal 0 1 := by
  have j : Function.Injective (fun u : ↥S => a u.val) :=
    fun u v e => Subtype.ext (i u.property v.property e)
  have b : Measurable (fun g : ↥S → ℝ => ∏ u : ↥S, f u (g u)) :=
    Finset.measurable_fun_prod _ fun u _ => (h _).comp (measurable_pi_apply u)
  have w := sampled_integral (white_crop j) b
  unfold white at w
  rw [integral_fintype_prod_eq_prod (fun u : ↥S => f u)] at w
  simp only [← Finset.prod_attach S]
  exact w

theorem last_distinct (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (k l m : ℕ) :
    Set.InjOn (fun u : Code m l => u (Fin.last l)) (used (keys k l m x)) := by
  intro a ha b hb' e
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb'
  unfold keys at e ⊢
  rw [key_together hg hb s hx]
  dsimp only at e
  rw [key_as_cluster,key_as_cluster,cluster_eq hg hb s hx,mesh_slice] at e
  exact e

theorem bundle_power (c : Pattern m l) (r : ℕ → ℝ) (f : ℝ → ℝ) :
    bundle c r (fixedMom f) =
      ∫ g, ∏ i, lossY (-f (field r g (c i))) ∂white (Wind m l) := by
  unfold bundle
  exact integral_congr_ae (Eventually.of_forall fun g => block_powers c
    (fun a => lossY (-f (field r g a))))

-- REPORTS
end SK
end
end
#check SK.wind_split_inj
#print axioms SK.wind_split_inj
#check SK.white_level
#print axioms SK.white_level
#check SK.white_distinct
#print axioms SK.white_distinct
#check SK.last_distinct
#print axioms SK.last_distinct
#check SK.bundle_power
#print axioms SK.bundle_power
