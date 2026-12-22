module
public import ProjectedThickness14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open Geo SurfaceCount SurfaceSigns Product14
variable {I : Type} {n p : ℕ} {b : Bool}

def Maps (b : Bool) (p : ℕ) {I : Type} {n : ℕ} (F : (I → ℝ) → Set (Space n)) :=
  ∃ K : ℕ, ∃ g : Fin K → (I → ℝ) → Space p → Space n,
    (∀ k j, SliceGraph b (fun x v => g k x v j)) ∧
    ∀ x, DimLE p (F x) → ∀ z ∈ F x, inBox z → ∃ k v, inBox v ∧ g k x v = z

theorem maps_one [Fintype I] (u : Scalar b) {F : (I → ℝ) → Set (Space n)} (hf : Format b F) : Maps b 1 F := by
  obtain ⟨K,g,hg,hc⟩ := Ruled.param_curves u hf
  refine ⟨K,fun k x v => g k x (v 0),?_,?_⟩
  · intro k j α U x v y hx hv hy
    exact hg k j hx (hv 0) hy
  intro x hd z hz _
  obtain ⟨i,t,ht,he⟩ := hc x hd z hz
  exact ⟨i,fun _ => t,fun _ => (abs_of_nonneg ht.1).trans_le ht.2,he⟩

theorem maps_empty {F : (I → ℝ) → Set (Space 0)} : Maps b p F := by
  refine ⟨1,fun _ _ _ => 0,fun _ j => j.elim0,?_⟩
  intro x _ z _ _
  exact ⟨0,0,fun _ => by simp,Subsingleton.elim _ _⟩

theorem box_put {s : ℝ} {v : Space n} (hs : |s| ≤ 1) (hv : inBox v) : inBox (Local.put s v) := by
  intro j
  cases j using Fin.cases with
  | zero => exact hs
  | succ k => exact hv k

/-- A finite family of single-valued definable maps from exactly p bounded real
parameters covers every boxed p-dimensional definable fibre. The output is
unnormalized: smoothness and derivative bounds are not asserted here. -/
theorem intrinsic_images [Fintype I] (u : Scalar b) (un : b = true → Local.Unary)
    (n : ℕ) : ∀ (p : ℕ) (_ : 0 < p) (F : (I → ℝ) → Set (Space n)), Format b F → Maps b p F := by
  induction n with
  | zero => exact fun _ _ _ _ => maps_empty
  | succ n ih =>
    intro p hp F hF
    cases p with
    | zero => omega
    | succ p =>
      cases p with
      | zero => exact maps_one u hF
      | succ q =>
        classical
        let T := shadow F (Fin.succEmb n)
        obtain ⟨L,g,hg,cg⟩ := ih (q+2) (by omega) T (shadow_form hF _)
        obtain ⟨M,h,hh,ch⟩ := ih (q+1) (by omega) (bad F) (bad_def hF)
        obtain ⟨D,s,hs,cs⟩ := sheets u hF
        let J := Fin L × Fin D ⊕ Fin M
        let e := Fintype.equivFin J
        let W : J → (I → ℝ) → Space (q+2) → Space (n+1) := Sum.elim
          (fun a x v => Local.put (s a.2 x (g a.1 x v)) (g a.1 x v))
          (fun a x v => Local.put (v 0) (h a x (Fin.tail v)))
        refine ⟨Fintype.card J,fun k => W (e.symm k),?_,?_⟩
        · intro k j
          change SliceGraph b (fun x v => W (e.symm k) x v j)
          rcases he : e.symm k with a|a
          · intro α U x v y hx hv hy
            cases j using Fin.cases with
            | zero =>
              apply plugMap (hg a.1) hx hv (fun l w => s a.2 (x l) w = y l)
              exact hs a.2 (fun i => old (hx i) n) (freshV b U n) (old hy n)
            | succ j => exact hg a.1 j hx hv hy
          intro α U x v y hx hv hy
          cases j using Fin.cases with
          | zero => exact eq (hv 0) hy
          | succ j => exact hh a j hx (fun i => hv i.succ) hy
        intro x hd z hz hb
        have eb : Local.put (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
        have ht : inBox (Fin.tail z) := fun j => hb j.succ
        rcases cs x (Fin.tail z) (z 0) (eb.symm ▸ hz) with thick|thin
        · obtain ⟨i,v,hv,he⟩ := ch x (thick_drop un hF x hd) _ thick ht
          refine ⟨e (.inr i),Local.put (z 0) v,box_put (hb 0) hv,?_⟩
          simp only [Equiv.symm_apply_apply]
          change Local.put (z 0) (h i x v) = z
          rw [he,eb]
        obtain ⟨j,hj⟩ := thin
        have hzT : Fin.tail z ∈ T x := ⟨z,hz,rfl⟩
        obtain ⟨i,v,hv,he⟩ := cg x (shadow_dim hd (Fin.succEmb n)) _ hzT ht
        refine ⟨e (.inl (i,j)),v,hv,?_⟩
        simp only [Equiv.symm_apply_apply]
        change Local.put (s j x (g i x v)) (g i x v) = z
        rw [he,hj,eb]

end EAC.ResultI.Count.HP.Uniform.Generic14
end
