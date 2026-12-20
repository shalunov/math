module
public import SKMField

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

def lowerT (A : BTable) : BTable := fun n => A (n-1)
def shareT (A : BTable) : BTable := fun n y => A n y / n
def payT (d : ℝ) (A : BTable) : BTable := fun n y => (n-d)*shareT A n y

theorem share_nice (a : niceCell A) : niceCell (shareT A) := by
  intro j
  change Tame (fun y => A j y / j)
  simp only [div_eq_mul_inv]
  exact tame_mul (a j) (tame_const _)

theorem pay_nice (a : niceCell A) (d : ℝ) : niceCell (payT d A) :=
  fun j => tame_mul (tame_const _) (share_nice a j)

theorem tag_payment (c : Pattern m l) (r : ℕ → ℝ) (M A : BTable) (d : ℝ) (i : Fin m) :
    tagged c r M (payT d A) i =
      (copies c (c i)-d)*tagged c r M (shareT A) i := by
  unfold tagged
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  rw [block_one_out,block_one_out,mul_left_comm]
  rfl

theorem tag_advance (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (k l m : ℕ) (r : ℕ → ℝ) (u : niceCell M) (a : niceCell A) (z : ∀ y, A 0 y = 0) :
    tagged (keys k l (m+1) x) r M (lowerT A) (Fin.last m) =
      ∑ i : Fin m, (closeTo k l i).indicator
        (fun y => tagged (keys k l m y) r M (shareT A) i) x := by
  let c := keys k l (m+1) x
  obtain ⟨f,b,h⟩ := stretch_exists hg hb s hx (Fin.castSucc_injective m) k l
  have eq (i : Fin m) : tagged (keys k l m x) r M (shareT A) i =
      tagged (beforeKey c) r M (shareT A) i :=
    tag_stretch u (share_nice a) r (Equiv.refl _) b h i
  have p (i : Fin m) : beforeKey c i = c (Fin.last m) ↔ x ∈ closeTo k l i := by
    unfold beforeKey c keys
    rw [key_together hg hb s hx,or_iff_right (Fin.castSucc_ne_last i)]
    rfl
  have q (g : Wind (m+1) l → ℝ) :
      pinBlock c (plug r M g) (plug r (lowerT A) g) (Fin.last m) =
        ∑ i : Fin m, if beforeKey c i = c (Fin.last m) then
          pinBlock (beforeKey c) (plug r M g) (plug r (shareT A) g) i else 0 :=
    fresh_pin c (plug r M g) (plug r A g) (fun _ => z _)
  change (∫ g, pinBlock c (plug r M g) (plug r (lowerT A) g) (Fin.last m) ∂white _) = _
  simp_rw [q]
  have j (i : Fin m) (_ : i ∈ Finset.univ) : Integrable (fun g => if beforeKey c i = c (Fin.last m)
      then pinBlock (beforeKey c) (plug r M g) (plug r (shareT A) g) i else 0) (white _) := by
    split_ifs
    · exact tame_int (tag_tame u (share_nice a) ..)
    exact integrable_zero ..
  rw [integral_finsetSum _ j]
  apply Finset.sum_congr rfl
  intro i _
  by_cases v : x ∈ closeTo k l i
  · simp only [if_pos ((p i).mpr v),Set.indicator_of_mem v]
    exact (eq i).symm
  simp only [if_neg (mt (p i).mp v),Set.indicator_of_notMem v,integral_zero]

-- REPORTS
end SK
end
end
#check SK.share_nice
#print axioms SK.share_nice
#check SK.pay_nice
#print axioms SK.pay_nice
#check SK.tag_payment
#print axioms SK.tag_payment
#check SK.tag_advance
#print axioms SK.tag_advance
