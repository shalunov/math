module
public import PfaffIntrinsicCurve14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Geo Uniform.Capture14
variable {I J : Type} {n : ℕ}
def blast (d : Option I→ℝ) (w : Space n) : Space n := fun i => w i*d none
def partD (D : (I→ℝ)→Set (Space n)) (d : Option I→ℝ) := {w | inBox w ∧ blast d w∈D (d∘some)}
def stretch (g : (I→ℝ)→Space n→ℝ) (d : Option I→ℝ) w := g (d∘some) (blast d w)
theorem blast_form {α : Type} {U : Set (α→ℂ)} {d : α→Option I→ℝ} {w : α→Space n}
    (hd : V b U d) (hw : V b U w) : V b U (fun a => blast (d a) (w a)) :=
  fun j=>Ruled.mul_term (hw j) (hd none)
theorem partD_form {D : (I→ℝ)→Set (Space n)} (h : Format b D) : Format b (partD D) := by
  apply format_of
  intro α U d w hd hw
  exact (Uniform.box_form hw).conj (evalFormat h (fun i=>hd (some i)) (blast_form hd hw))
theorem stretch_form {g : (I→ℝ)→Space n→ℝ} (h : SliceGraph b g) : SliceGraph b (stretch g) :=
  fun d w y => h (fun i=>d (some i)) (blast_form d w) y
def incidence (E : J→Bool) (X Y : J→(I→ℝ)→Space n→ℝ) (g : (I→ℝ)→Space n→ℝ)
    (D : (I→ℝ)→Set (Space n)) (x : I→ℝ) :=
  {z|∃v∈D x,(∀j,Y j x v=value (E j) (X j x v)) ∧ g x v=z}

/-- No boundedness of the carrier, output, arguments or real parameters.
All quantifier alternations in the ambient semialgebraic maps and domain
are allowed. A single point is not required to lie on a transverse branch. -/
theorem spatial_witness [Fintype I] [Fintype J] (E : J→Bool)
    {X Y : J→(I→ℝ)→Space n→ℝ} (hx : ∀j,SliceGraph false (X j)) (hy : ∀j,SliceGraph false (Y j))
    {g : (I→ℝ)→Space n→ℝ} (hg : SliceGraph false g)
    {D : (I→ℝ)→Set (Space n)} (hD : Format false D) :
    ∃K,∀x,DimLE 1 (D x) → interior (incidence E X Y g D x)=∅ → Size (·∈incidence E X Y g D x) K := by
  classical
  obtain ⟨K,H⟩ := bounded_intrinsic E (fun j=>stretch_form (hx j)) (fun j=>stretch_form (hy j))
    (stretch_form hg) (partD_form hD)
  refine ⟨K,fun x dim thin s hs=>?_⟩
  have pick (y : ↥s) := hs y.val y.property
  choose v hv eq ev using pick
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun u : ↥s × Fin n=>|v u.1 u.2|)
  let R := max 1 B
  let d := Exact14.field x R
  have pos : 0<R := zero_lt_one.trans_le (le_max_left ..)
  have cancel (w : Space n) : blast d (fun j=>w j /R)=w := by
    funext j;change w j /R * R =w j;field_simp
  have same : partD D d=Geo.normalized R (D x) := by
    ext w;change (inBox w ∧ _∈D x) ↔ inBox w ∧ (R=0→_) ∧ (R≠0→_)
    exact ⟨fun h=>⟨h.1,fun e=>(pos.ne' e).elim,fun _=>h.2⟩,fun h=>⟨h.1,h.2.2 pos.ne'⟩⟩
  have dd : DimLE 1 (partD D d) := same.symm ▸ dim_normalized dim R
  let A := sect E (fun j=>stretch (X j)) (fun j=>stretch (Y j)) (stretch g) (partD D) d
  have sub : A ⊆ incidence E X Y g D x := by
    rintro z ⟨w,h,_,eq,rfl⟩
    exact ⟨blast d w,h.2,eq,rfl⟩
  have ht : interior A=∅ := subset_empty_iff.mp (thin ▸ interior_mono sub)
  apply H d dd ht s
  intro y hy
  let j : ↥s := ⟨y,hy⟩
  let w : Space n := fun i=>v j i / R
  have box : inBox w := by
    intro i
    change |v j i /R|≤1
    rw [abs_div,abs_of_pos pos,div_le_one pos]
    exact (hB (mem_range_self (⟨j,i⟩ : ↥s × Fin n))).trans (le_max_right ..)
  have e : blast d w =v j := cancel _
  refine ⟨w,⟨box,?_⟩,box,?_,?_⟩
  · change blast d w ∈ D x
    rw [e];exact hv j
  · change ∀l,Y l x (blast d w)=value (E l) (X l x (blast d w))
    rw [e];exact eq j
  change g x (blast d w)=y
  rw [e];exact ev j
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
