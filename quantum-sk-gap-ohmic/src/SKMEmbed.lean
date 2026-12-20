module
public import SKMKeys

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}

abbrev Stretch (m n l : ℕ) := Fin (l+1) → Finset (Fin m) → Finset (Fin n)

def stretchKey (f : Stretch m n l) (y : Code m l) : Code n l := fun j => f j (y j)

def stretchWind (f : Stretch m n l) (z : Wind m l) : Wind n l := (z.1,f z.1.castSucc z.2)

theorem stretch_inj {f : Stretch m n l} (a : ∀ j, Function.Injective (f j)) :
    Function.Injective (stretchKey f) ∧ Function.Injective (stretchWind f) := by
  constructor
  · exact fun _ _ h => funext fun j => a j (congrFun h j)
  rintro ⟨i,u⟩ ⟨j,w⟩ h
  obtain ⟨rfl,b⟩ := Prod.mk.inj h
  exact Prod.ext rfl (a _ b)

theorem stretch_exists (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    {e : Fin m → Fin n} (he : Function.Injective e) (k l : ℕ) :
    ∃ f : Stretch m n l, (∀ j, Function.Injective (f j)) ∧
      ∀ i, keyAt (firstPanel n x) k l (e i) =
        stretchKey f (keyAt (keySub (firstPanel n x) e) k l i) := by
  let g := fun i => keyAt (firstPanel n x) k l (e i)
  let h := keyAt (keySub (firstPanel n x) e) k l
  let f : Stretch m n l := fun j U =>
    if t : ∃ i, h i j = U then g t.choose j else U.image e
  have u (j) (U) (i) : e i ∈ f j U ↔ i ∈ U := by
    dsimp only [f]
    split_ifs with t
    · unfold g
      rw [key_pull he]
      exact iff_of_eq (congrArg (i ∈ ·) t.choose_spec)
    simp [he.eq_iff]
  refine ⟨f,fun j _ _ w => Finset.ext fun i => (u j _ i).symm.trans (w ▸ u j _ i),?_⟩
  intro i
  funext j
  change g i j = f j (h i j)
  have t : ∃ a, h a j = h i j := ⟨_,rfl⟩
  dsimp only [f]
  rw [dif_pos t]
  have b : i ∈ h t.choose j := by rw [t.choose_spec];simp [h,keyAt,meet_mem]
  have a : e i ∈ g t.choose j := (key_pull he ..).mpr b
  unfold g at a ⊢
  rw [key_as_cluster] at a
  rw [key_as_cluster,key_as_cluster,eq_comm,cluster_eq hg hb s hx]
  exact (Finset.mem_filter.mp a).2

theorem white_crop {I J : Type} [Fintype I] [Fintype J] {f : I → J}
    (h : Function.Injective f) :
    MeasurePreserving (fun x i => x (f i)) (white J) (white I) := by
  have u : iIndepFun (fun (i : J) (x : J → ℝ) => x i) (white J) :=
    iIndepFun_pi (μ:=fun _ : J => gaussianReal 0 1) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have b := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (f i)).aemeasurable)).mp (u.precomp h)
  refine ⟨by fun_prop,b.trans ?_⟩
  unfold white
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : J => gaussianReal 0 1) (f i)).map_eq

-- REPORTS
end SK
end
end
#check SK.stretch_inj
#print axioms SK.stretch_inj
#check SK.stretch_exists
#print axioms SK.stretch_exists
#check SK.white_crop
#print axioms SK.white_crop
