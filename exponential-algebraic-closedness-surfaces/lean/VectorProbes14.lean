module
public import VectorBest14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo SurfaceCount SurfaceSigns Trace14 Capture14
variable {I J : Type} [Fintype I] [Fintype J] {b : Bool} {r : ℕ}
def Probes (W : Set (Space 1 → Space 1)) (r K B : ℕ) (h : J → Space (p+1) → ℝ) (M : ℕ) :=
  ∃ X : Fin K → ℕ → ℝ → ℝ, (∀i, Profile r B (X i)) ∧ ∀t,unit t →
    ∃i a,unit a ∧ X i 0 a=t ∧ scalarClock (X i 0)∈W ∧ ∀s,unit s →
      unit (X i 0 s) ∧ ∀k v,cube v → |X i 1 s*xder (h k) (X i 0 s) v| ≤ B*(2+p*(M:ℝ))

theorem joint [Nonempty J] (u : Scalar b) (Good : (I → ℝ) → Prop) {h : J → (I → ℝ) → Space (p+1) → ℝ}
    (hf : ∀k, SliceGraph b (h k)) (M : ℕ)
    (hb : ∀ k x, Good x → ∀ t y, unit t → cube y → |h k x (Local.put t y)| ≤ 1)
    (hd : ∀ k x, Good x → ∀ z, cube z → DifferentiableAt ℝ (h k x) z)
    (hy : ∀ k x, Good x → ∀ z, cube z → ∀l : Fin p, |delta l.succ (h k x) z| ≤ M) (hr : 0<r) :
    ∃W, Catalogue b W ∧ ∃ K B, ∀x,Good x → Probes W r K B (fun k=>h k x) M := by
  classical
  choose W hW cW num bound H using bank_finest u Good hf M hb hd hy hr
  choose exc he using fun j => exceptional u Good (hf j) M (hb j) (hd j) (hy j)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  let T := (Σ j, Fin (num j)) ⊕ (Σ j, Fin (exc j))
  let e := Fintype.equivFin T
  refine ⟨{g | ∃ j, g ∈ W j},finite_union W hW,Fintype.card T,B,fun x goodP => ?_⟩
  choose D hD using fun j => H j x goodP
  choose c hc hee using fun j => enum_small (he j x goodP) (fun _ ht => ht.1)
  let X : T → ℕ → ℝ → ℝ := Sum.elim (fun z => (D z.1 z.2).val (0 : Fin (p+1)).castSucc)
    (fun z k _ => if k=0 then c z.1 z.2 else 0)
  refine ⟨fun i => X (e.symm i),?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [e.symm_apply_apply]
    cases j with
    | inl a =>
      have H' := (D a.1 a.2).2 (0 : Fin (p+1)).castSucc
      change Profile r B _
      exact { H' with slope := fun t ht => (H'.slope t ht).trans (by exact_mod_cast hB (mem_range_self a.1)) }
    | inr a =>
      exact (constant r B (fun _ : Fin 1 => c a.1 a.2) (fun _ => hc _ _) |>.2 0)
  intro t ht
  by_cases good : ∀ j, BddAbove (values (h j x) t)
  · obtain ⟨j,y,hy'⟩ := finest_exists h ht good
    obtain ⟨i,a,ha,ea,mem,allv⟩ := hD j t ht ⟨y,hy'⟩
    refine ⟨e (.inl ⟨j,i⟩),a,ha,?_,?_,?_⟩ <;> simp only [e.symm_apply_apply]
    · exact ea
    · exact ⟨j,mem⟩
    intro s hs
    obtain ⟨us,hall⟩ := allv s hs
    exact ⟨us,fun k v hv => (hall k v hv).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hB (mem_range_self j)) (by positivity))⟩
  push Not at good
  obtain ⟨j,hj⟩ := good
  obtain ⟨i,ei⟩ := hee j t ⟨ht,hj⟩
  refine ⟨e (.inr ⟨j,i⟩),1/2,by norm_num [unit],?_,?_,?_⟩ <;> simp only [e.symm_apply_apply]
  · simpa [X] using ei
  · exact ⟨j,by simpa [X] using cW j (c j i)⟩
  simp [X,ei,ht,show 0 ≤ (B:ℝ)*(2+p*(M:ℝ)) by positivity]

end EAC.ResultI.Count.HP.Uniform.ManyCapture14
