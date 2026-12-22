module
public import DoubleBase14
public import JetSigns14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Exact14
open Geo SurfaceCount SurfaceSigns
variable {I : Type} {b : Bool} {r : ℕ}

def pivotRel (e : Equiv.Perm (Fin 3)) (F : (I → ℝ) → Set (Space 3))
    (w : I ⊕ Fin 2 → ℝ) (_ y : ℝ) :=
  putL e (w ∘ Sum.inr,y) ∈ F (w ∘ Sum.inl)

theorem pivotForm (e : Equiv.Perm (Fin 3)) {F : (I → ℝ) → Set (Space 3)} (hF : Format b F) :
    Rel b (pivotRel e F) := by
  intro α U w t y hw _ hy
  exact evalFormat hF (x := fun a => w a ∘ Sum.inl) (fun i => hw (.inl i))
    (joined (e := e) (z := fun a => w a ∘ Sum.inr) (fun j => hw (.inr j)) hy)

theorem base_put (e : Equiv.Perm (Fin 3)) (v : Space 2) (y : ℝ) : baseAt e (putL e (v,y)) = v := by
  funext j
  exact putL_coord e (v,y) j.succ

theorem pivot_discrete (q : Equation I 2) (j : Fin 3) (x : I → ℝ) (v : Space 2) :
    interior {y | putL (orientation j) (v,y) ∈ sector q j x} = ∅ := by
  let e := orientation j
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  let z := putL e (v,y)
  have hy' : z ∈ sector q j x := interior_subset (s := {a | putL e (v,a) ∈ sector q j x}) hy
  have hz : baseAt e z = v := base_put e v y
  have hh : z (e 0) = y := putL_coord e (v,y) 0
  obtain ⟨g,_,hval,_,huniq,_,_⟩ := sector_branches q x z j hy'
  change g (baseAt e z) = z (e 0) at hval
  rw [hz,hh] at hval
  change ∀ᶠ p in 𝓝 (baseAt e z,z (e 0)), val q (x,putL e p) = 0 → g p.1 = p.2 at huniq
  rw [hz,hh] at huniq
  have hlim : Tendsto (fun a : ℝ => (v,a)) (𝓝 y) (𝓝 (v,y)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hlocal : ∀ᶠ a in 𝓝 y, a ∈ {a | putL e (v,a) ∈ sector q j x} :=
    mem_interior_iff_mem_nhds.mp hy
  have hsing : ∀ᶠ a in 𝓝 y, a = y := by
    filter_upwards [hlim.eventually huniq,hlocal] with a ha ha'
    exact (ha ha'.1.2.1).symm.trans hval
  have hs : y ∈ interior ({y} : Set ℝ) := mem_interior_iff_mem_nhds.mpr hsing
  simp at hs

def branchDomain (e : Equiv.Perm (Fin 3)) (F : (I → ℝ) → Set (Space 3))
    (g : (I → ℝ) → Space 2 → ℝ) (x : I → ℝ) :=
  {v | putL e (v,g x v) ∈ F x}

theorem domain_form (e : Equiv.Perm (Fin 3)) {F : (I → ℝ) → Set (Space 3)}
    {g : (I → ℝ) → Space 2 → ℝ} (hf : Format b F) (hg : SliceGraph b g) :
    Format b (branchDomain e F g) := by
  let U := joint (parameters I) (vars 2)
  have hx : V b U Prod.fst := fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hz : V b U Prod.snd := fun j => .var (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  have he : Form b U (fun a => ∃ y, g a.1 a.2 = y ∧ putL e (a.2,y) ∈ F a.1) := by
    apply ex
    exact (hg (wv hx) (wv hz) (fresh b U)).conj (evalFormat hf (wv hx) (joined (wv hz) (fresh b U)))
  exact he.congr (fun _ => by simp [branchDomain])

theorem DoubleCover.increase {n r K B C : ℕ} {X : Set (Space n)} (h : DoubleCover r K B X) (le : B ≤ C) :
    DoubleCover r K C X := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,fun i j => (hg i j).mono le,he⟩

/-- The finite root selectors and their domains all use the chosen dominant
pivot, not necessarily coordinate 0. On a whole doubled parameter square,
the same selector supplies a height in the chosen signed piece. -/
theorem ranked_bases [Fintype I] (q : Equation I 2) (j : Fin 3)
    {F : (I → ℝ) → Set (Space 3)} (hF : Format false F) (hs : ∀ x, F x ⊆ sector q j x)
    (hr : 0 < r) :
    ∃ N : ℕ, ∃ g : Fin N → (I → ℝ) → Space 2 → ℝ, (∀ i, SliceGraph false (g i)) ∧
      (∀ x z, z ∈ F x → ∃ i, g i x (baseAt (orientation j) z) = z (orientation j 0)) ∧
      ∃ B : ℕ, ∃ num : Fin N → ℕ, ∀ i x,
        DoubleCover r (num i) B (branchDomain (orientation j) F (g i) x) := by
  let e := orientation j
  let R := pivotRel e F
  have hR : Rel false R := pivotForm e hF
  obtain ⟨N,hN⟩ := parameter_bound scalar_false hR
  obtain ⟨f,hf,hcover⟩ := ranks N hR
  let g := fun (i : Fin N) (x : I → ℝ) (v : Space 2) => f i (Sum.elim x v) 0
  have graph (i) : SliceGraph false (g i) := by
    intro α U x v y hx hv hy
    apply hf i (x := fun a => Sum.elim (x a) (v a)) _ (c 0) hy
    rintro (i|j)
    · exact hx i
    exact hv j
  refine ⟨N,g,graph,?_,?_⟩
  · intro x z hz
    let v := baseAt e z
    let w := Sum.elim x v
    have empty : interior {y | R w 0 y} = ∅ := by
      apply subset_empty_iff.mp
      exact (interior_mono (show {y | R w 0 y} ⊆ {y | putL e (v,y) ∈ sector q j x}
        from fun y hy => hs x hy)).trans (pivot_discrete q j x v).le
    apply hcover w 0 (hN w 0 empty)
    change putL e (baseAt e z,z (e 0)) ∈ F x
    rwa [rebuilt]
  choose num bd h using fun i => planar scalar_false (domain_form e hF (graph i)) hr
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bd
  refine ⟨B,fun i => num i * 9,fun i x => (double_cover (h i x ?_)).increase (hB (mem_range_self i))⟩
  intro v hv l
  have H := (hs x hv).1.1 (e l.succ)
  simpa only [putL_coord,Local.put,Fin.cons_succ] using H

theorem signed_bases [Fintype I] (q : Equation I 2) (j : Fin 3)
    (W : Finset (List (Fin 2))) (s : W → Fin 3) (hr : 0 < r) :
    ∃ N : ℕ, ∃ g : Fin N → (I → ℝ) → Space 2 → ℝ, (∀ i, SliceGraph false (g i)) ∧
      (∀ x z, z ∈ signPiece q j W s x → ∃ i, g i x (baseAt (orientation j) z) = z (orientation j 0)) ∧
      ∃ B : ℕ, ∃ num : Fin N → ℕ, ∀ i x,
        DoubleCover r (num i) B (branchDomain (orientation j) (signPiece q j W s) (g i) x) :=
  ranked_bases q j (pieceFormat q j W s) (fun _ _ hz => hz.1) hr
end EAC.ResultI.Count.HP.Uniform.Exact14
end
