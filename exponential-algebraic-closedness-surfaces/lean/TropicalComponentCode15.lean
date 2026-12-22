module
public import AllChartInput14
public import ChartFrechet14
public import Components8
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Component15
open Geo Trace14 Minor14 SurfaceCount
variable {n p N K B : ℕ} {I : Type}

abbrev Slots (D : Fin N → Bank false p n) (K : ℕ) :=
  (Σ _i : Fin K, Σ j : Fin N, (D j).Param)

def group (D : Fin N → Bank false p n) (R : Set (Fin K × Fin N)) (q : Slots D K → ℝ) :
    Set (Space n) :=
  {z | ∃ i j, (i,j)∈R ∧ ∃u, cube u ∧ (D j).eval (fun s => q ⟨i,j,s⟩) u = z}

/-- A single bank of semialgebraic chart images represents every relative
clopen subset of every bounded fibre. No coding of an arbitrary open subset
or quantification over functions occurs in the resulting family. -/
theorem clopen_description [NeZero n] [Fintype I] {F : (I→ℝ)→Set (Space n)}
    (hf : Format false F) :
    ∃N K : ℕ, ∃D : Fin N→Bank false (n+2) n, ∀x, (∀z∈F x, inBox z) →
      ∀ U : Set (F x), IsClopen U →
      ∃R : Set (Fin K × Fin N), ∃q : Slots D K→ℝ, group D R q = Subtype.val '' U := by
  classical
  have en : enc false (fun _ : I→ℝ => id : _ → Space n → Space n) := by
    intro j α V x z y hx hz hy; exact eq (hz j) hy
  obtain ⟨W,⟨N,D,bank⟩,K,B,cover⟩ := all_named_images (b:=false) (p:=n+2) (r:=1)
    (by intro h; cases h) (by omega) (by decide) hf en
  refine ⟨N,K,D,?_⟩
  intro x hb U hU
  have dim : DimLE (n+2) (F x) := by
    intro e; have := Fintype.card_le_of_injective e e.injective; simp at this
  obtain ⟨g,jets,atlas⟩ := cover x ⟨dim,hb,hb⟩
  simp only [id_eq,image_id'] at atlas
  let Wt (i : Fin K) (j : Fin N) := ∃v,(D j).eval v=g i
  let q (s : Slots D K) : ℝ := if h : Wt s.1 s.2.1 then (Classical.choose h) s.2.2 else 0
  have qspec (i j) (h : Wt i j) : (D j).eval (fun s => q ⟨i,j,s⟩) = g i := by
    simpa only [q,dif_pos h] using Classical.choose_spec h
  let A := Subtype.val '' U
  let H (i : Fin K) := g i '' {v : Space (n+2) | cube v}
  let R := {s : Fin K × Fin N | Wt s.1 s.2 ∧ H s.1 ⊆ A}
  refine ⟨R,q,Subset.antisymm ?_ ?_⟩
  · rintro z ⟨i,j,⟨ex,sub⟩,u,hu,e⟩
    exact sub ⟨u,hu,(congrFun (qspec i j ex).symm u).trans e⟩
  rintro z ⟨z,hz,rfl⟩
  obtain ⟨i,ig,hin,u,hu,he⟩ := atlas z z.property
  obtain ⟨j,v,hv⟩ := bank _ ig
  have E : Wt i j := ⟨v,hv⟩
  have sub : H i ⊆ F x := by rintro y ⟨a,ha,rfl⟩; exact hin a ha
  have pc : IsPreconnected (H i) := (Local.cube_preconnected _).image _ (continuousOn_pi.mpr
    (fun j => ((jets i j).contDiffOn (k:=0) (by decide)).continuousOn))
  have ps : IsPreconnected ((Subtype.val : F x → Space n) ⁻¹' H i) :=
    IsInducing.subtypeVal.isPreconnected_image.mp (by rwa [Subtype.image_preimage_coe,inter_eq_right.mpr sub])
  have ph : z.val ∈ H i := ⟨u,hu,he⟩
  have contained := ps.subset_isClopen hU ⟨z,ph,hz⟩
  refine ⟨i,j,⟨E,?_⟩,u,hu,(congrFun (qspec _ _ E) u).trans he⟩
  intro y hy
  exact ⟨⟨y,sub hy⟩,contained hy,rfl⟩

end EAC.ResultI.Count.HP.Uniform.Component15
end
