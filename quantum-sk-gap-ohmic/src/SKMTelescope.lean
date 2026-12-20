module
public import SKMVariation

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

def coefficientGF (ρ : ProbabilityMeasure ReplicaTape) (k l : ℕ) (r : ℕ → ℝ)
    (M : BTable) (n : ℕ) :=
  mixKeys ρ k (fun c : Pattern (n+1) l => bundle c r M) / ((n:ℝ)+1)

theorem mix_diff {F : ℝ → Pattern m l → ℝ} {U V : Pattern m l → Fin m → ℝ}
    (ρ : ProbabilityMeasure ReplicaTape) (k : ℕ)
    (h : ∀ c, HasDerivAt (fun u => F u c) (∑ i, (U c i - V c i)) t) :
    HasDerivAt (fun u => mixKeys ρ k (F u))
      (∑ i, (mixKeys ρ k (fun c => U c i) - mixKeys ρ k (fun c => V c i))) t := by
  simp only [mix_expand]
  refine (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun c _ => (h c).const_mul (ρ.toMeasure.real {x | keys k l m x = c}))).congr_deriv ?_
  simp only [Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun c i => ρ.toMeasure.real {x | keys k l m x = c} * V c i)]

theorem coefficient_diff (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (h : primitiveCell (slabMass (overlapMarginal ρ) k l) M B A) (r : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => coefficientGF ρ k l r (tween M B u) n)
      (markPin ρ k l r (tween M B t) A n - markPin ρ k l r (tween M B t) A (n+1)) t := by
  let d := slabMass (overlapMarginal ρ) k l
  have y := mix_diff (m:=n+1) (l:=l) (F:=fun u c => bundle c r (tween M B u))
    (U:=fun c => tagged c r (tween M B t) (lowerT A))
    (V:=fun c => tagged c r (tween M B t) (payT d A))
    ρ k (fun c => bundle_deriv h r c t)
  refine (y.div_const ((n:ℝ)+1)).congr_deriv ?_
  obtain ⟨a,b,v,z,_⟩ := h
  have w := tween_nice a b t
  have e (i : Fin (n+1)) :
      mixKeys ρ k (fun c : Pattern (n+1) l => tagged c r (tween M B t) (lowerT A) i) =
      markPin ρ k l r (tween M B t) A n :=
    tag_exchange hg hb s k l w (fun _ => v _) r i (Fin.last n)
  simp only [e,d,selected_tag hg hb s k l r w v z,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp

theorem gf_diff (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (h : primitiveCell (slabMass (overlapMarginal ρ) k l) M B A) (r : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => ∑ i ∈ Finset.range n, coefficientGF ρ k l r (tween M B u) i)
      (-markPin ρ k l r (tween M B t) A n) t := by
  refine (HasDerivAt.fun_sum (u:=Finset.range n)
    (fun i _ => coefficient_diff hg hb s h r i t)).congr_deriv ?_
  rw [Finset.sum_range_sub',tag_zero hg hb s k l r (tween_nice h.1 h.2.1 t) h.2.2.1 h.2.2.2.1,zero_sub]

-- REPORTS
end SK
end
end
#check SK.mix_diff
#print axioms SK.mix_diff
#check SK.coefficient_diff
#print axioms SK.coefficient_diff
#check SK.gf_diff
#print axioms SK.gf_diff
