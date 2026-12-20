module
public import SKRExactRestore

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def oldIndex (a : Bond n) : Bond (n+1) := (Fin.castAdd 1 a.1,Fin.castAdd 1 a.2)
def newIndex (a : Fin n) : Pair (n+1) :=
  ⟨(Fin.castAdd 1 a,lastSpin n),by
    change a.val < n+0
    exact a.isLt⟩

theorem old_inj (n : ℕ) : Function.Injective (oldIndex (n:=n)) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg (fun p => p.1.val) h)) (Fin.ext (congrArg (fun p => p.2.val) h))

theorem new_inj (n : ℕ) : Function.Injective (newIndex (n:=n)) :=
  fun _ _ h => Fin.ext (congrArg (fun p => p.val.1.val) h)

theorem fresh_eq (g : Sample (n+1)) (i : Fin n) :
    freshRow g i = coupling (newIndex i) g := by
  rw [freshRow,div_eq_inv_mul]; rfl

theorem old_meas (n : ℕ) : Measurable (bathBonds (n:=n)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem fresh_meas (n : ℕ) : Measurable (freshRow (n:=n)) :=
  measurable_pi_lambda _ fun i => by simp_rw [fresh_eq]; exact coupling_meas _

theorem deleted_disorder (n : ℕ) : (disorder (n+1)).map bathBonds = disorder n := by
  have e := (independent (n+1)).precomp (old_inj n)
  change (disorder (n+1)).map (fun g => fun i : Bond n => g (oldIndex i)) = _
  rw [e.map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)]
  simp only [standard]
  rfl

theorem fresh_disorder (n : ℕ) :
    (disorder (n+1)).map freshRow = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  have e := (coupled_independent (n+1)).precomp (new_inj n)
  rw [show (freshRow (n:=n)) = (fun g => fun i : Fin n => coupling (newIndex i) g)
    from funext fun g => funext (fresh_eq g)]
  rw [e.map_fun_eq_pi_map (fun _ => (coupling_meas _).aemeasurable)]
  simp only [coupling_law]

def oldSet (n : ℕ) : Finset (Bond (n+1)) := Finset.univ.image oldIndex

theorem fresh_independent (n : ℕ) : IndepFun bathBonds freshRow (disorder (n+1)) := by
  have e : Disjoint (oldSet n) (oldSet n)ᶜ := disjoint_compl_right
  have d := (independent (n+1)).indepFun_finset _ _ e (fun _ => measurable_pi_apply _)
  have u : Measurable (bathBonds ∘ extend (oldSet n)) := (old_meas n).comp (extend_meas _)
  have v : Measurable (freshRow ∘ extend (oldSet n)ᶜ) := (fresh_meas n).comp (extend_meas _)
  have a : (bathBonds ∘ extend (oldSet n)) ∘ (fun g : Sample (n+1) => fun i : oldSet n => g i.val) =
      bathBonds := by
    funext g i
    have h : oldIndex i ∈ oldSet n := Finset.mem_image_of_mem _ (mem_univ _)
    change extend (oldSet n) (fun k => g k.val) (oldIndex i) = g (oldIndex i)
    rw [extend,dif_pos h]
  have b : (freshRow ∘ extend (oldSet n)ᶜ) ∘ (fun g : Sample (n+1) => fun i : ↥((oldSet n)ᶜ) => g i.val) =
      freshRow := by
    have l (i : Fin n) : Fin.castAdd 1 i ≠ lastSpin n := fun h => i.isLt.ne (congrArg Fin.val h)
    funext g i
    have h : (Fin.castAdd 1 i,lastSpin n) ∈ (oldSet n)ᶜ := by
      rw [Finset.mem_compl]
      intro k
      obtain ⟨p,_,r⟩ := Finset.mem_image.mp k
      exact l p.2 (congrArg Prod.snd r)
    have k : (lastSpin n,Fin.castAdd 1 i) ∈ (oldSet n)ᶜ := by
      rw [Finset.mem_compl]
      intro w
      obtain ⟨p,_,r⟩ := Finset.mem_image.mp w
      exact l p.1 (congrArg Prod.fst r)
    simp only [Function.comp_apply,freshRow,extend,dif_pos h,dif_pos k]
  have f := d.comp u v
  rw [a,b] at f
  exact f

theorem joint_deletion_law (n : ℕ) :
    (disorder (n+1)).map (fun g => (bathBonds g,freshRow g)) =
      (disorder n).prod (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  rw [(fresh_independent n).map_prod_eq_prod_map_map (old_meas n).aemeasurable
    (fresh_meas n).aemeasurable,deleted_disorder,fresh_disorder]

-- REPORTS
end SK
end
end
#check SK.old_inj
#print axioms SK.old_inj
#check SK.new_inj
#print axioms SK.new_inj
#check SK.fresh_eq
#print axioms SK.fresh_eq
#check SK.old_meas
#print axioms SK.old_meas
#check SK.fresh_meas
#print axioms SK.fresh_meas
#check SK.deleted_disorder
#print axioms SK.deleted_disorder
#check SK.fresh_disorder
#print axioms SK.fresh_disorder
#check SK.fresh_independent
#print axioms SK.fresh_independent
#check SK.joint_deletion_law
#print axioms SK.joint_deletion_law
