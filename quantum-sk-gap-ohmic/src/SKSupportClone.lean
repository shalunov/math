module
public import SKReplicaDuplicate
public import Mathlib.MeasureTheory.Measure.Support
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

theorem support_hit (ρ : ProbabilityMeasure ReplicaTape) (h : 0 < ρ.toMeasure.real A) :
    ∃ x ∈ ρ.toMeasure.support, x ∈ A := by
  by_contra! g
  have w : A ⊆ ρ.toMeasure.supportᶜ := fun x a b => g x b a
  have r := measure_mono_null w (Measure.measure_compl_support (μ:=ρ.toMeasure))
  simp [measureReal_def,r] at h

theorem positive_view (s : x ∈ ρ.toMeasure.support) (a : IsOpen A) (u : x ∈ A) :
    0 < ρ.toMeasure.real A :=
  ENNReal.toReal_pos ((Measure.mem_support_iff_forall x).mp s A (a.mem_nhds u)).ne' (measure_ne_top _ _)

theorem clone_box (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (l : e < m) (h : 1 < m)
    {S : Set (ReplicaPanel m)} (o : IsOpen S) (a : firstPanel m x ∈ S)
    (b : IsOpen B) (r : ∀ j, j < m → j ≠ e → x (e,j) ∈ B) :
    ∃ y ∈ ρ.toMeasure.support, firstPanel m y ∈ S ∧
      firstPanel m (shiftTape (Equiv.swap e m) y) ∈ S ∧ y (e,m) ∈ B ∧ y (m,e) ∈ B := by
  let U := S ∩ ⋂ j : Fin m, ⋂ (_ : j.val ≠ e), {p : ReplicaPanel m | p (⟨e,l⟩,j) ∈ B}
  have w : IsOpen U := o.inter (isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => b.preimage (show Continuous (fun p : ReplicaPanel m => p (⟨e,l⟩,j)) by fun_prop))
  have z : firstPanel m x ∈ U := ⟨a,Set.mem_iInter.mpr fun j =>
    Set.mem_iInter.mpr fun t => r _ j.isLt t⟩
  have g : Seen m (firstPanel m ⁻¹' U) := ⟨U,w.measurableSet,rfl⟩
  have p := positive_view hx (w.preimage (first_panel_cont m)) z
  obtain ⟨y,hy,⟨⟨⟨v₁,v₂⟩,j⟩,k⟩⟩ := support_hit ρ (duplicate_positive hg hb s g p l h
    b.measurableSet (fun y d i t f => Set.mem_iInter.mp (Set.mem_iInter.mp d.2 ⟨i,t⟩) f))
  exact ⟨y,hy,v₁.1,v₂.1,j,k⟩

theorem support_clone (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (l : e < m) (h : 1 < m)
    (r : ∀ j, j < m → j ≠ e → pairRead x e j ≤ q) :
    ∃ y ∈ ρ.toMeasure.support, firstPanel m y = firstPanel m x ∧
      firstPanel m (shiftTape (Equiv.swap e m) y) = firstPanel m x ∧
      pairRead y e m ≤ q ∧ pairRead y m e ≤ q := by
  let f := fun y : ReplicaTape => ((firstPanel m y,firstPanel m (shiftTape (Equiv.swap e m) y)),
    (max q (pairRead y e m),max q (pairRead y m e)))
  have c : Continuous f := by unfold f shiftTape;fun_prop
  have d := (Measure.isClosed_support (μ:=ρ.toMeasure)).isCompact.image c
  have v : ((firstPanel m x,firstPanel m x),(q,q)) ∈ f '' ρ.toMeasure.support := by
    rw [← d.isClosed.closure_eq,mem_closure_iff]
    intro L o a
    obtain ⟨U,V,u,v,p,w,l'⟩ := isOpen_prod_iff.mp o _ _ a
    obtain ⟨R,T,j,k,d,g,i⟩ := isOpen_prod_iff.mp u _ _ p
    obtain ⟨W,Z,b,t,z,y,m'⟩ := isOpen_prod_iff.mp v _ _ w
    let B : Set ↥Band := {a | max q a.val ∈ W ∩ Z}
    have ob : IsOpen B := (b.inter t).preimage
      (show Continuous (fun a : ↥Band => max q a.val) by fun_prop)
    have rr (i : ℕ) (l : i < m) (a : i ≠ e) : x (e,i) ∈ B := by
      change max q (pairRead x e i) ∈ W ∩ Z
      rw [max_eq_left (r i l a)]
      exact ⟨z,y⟩
    obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := clone_box hg hb s hx l h (j.inter k) ⟨d,g⟩ ob rr
    exact ⟨f p,l' ⟨i ⟨h₁.1,h₂.2⟩,m' ⟨h₃.1,h₄.2⟩⟩,p,hp,rfl⟩
  obtain ⟨y,hy,z⟩ := v
  simp only [f,Prod.mk.injEq,max_eq_left_iff] at z
  exact ⟨y,hy,z.1.1,z.1.2,z.2⟩

-- REPORTS
end SK
end
end
#check SK.support_hit
#print axioms SK.support_hit
#check SK.positive_view
#print axioms SK.positive_view
#check SK.clone_box
#print axioms SK.clone_box
#check SK.support_clone
#print axioms SK.support_clone
