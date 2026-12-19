module
public import OpenCut8
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local

variable {n w : ℕ} {A : Set (Set (Space n))}

theorem point_cover (u : Unary) (h : Family true A) (hd : ∀ X ∈ A, DimLE 0 X) :
    ∃ l, ∀ X ∈ A, ∃ Z : Fin l → Set (Space n), (∀ i, Z i ⊆ X ∧ (Z i).Subsingleton) ∧
      ∀ x ∈ X, ∃ i, x ∈ Z i := by
  obtain ⟨l,hl⟩ := uniform_components u h
  refine ⟨l,fun X hx => ?_⟩
  obtain ⟨Z,hZ,hcov⟩ := hl X hx
  obtain ⟨I,inst,F,hf,hA⟩ := h
  obtain ⟨t,ht⟩ := hA X hx
  have hdef : Def X := ht ▸ fiber_def (F := F) hf t
  let s : Fin 0 ↪ Fin n := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  obtain ⟨z,_,hz⟩ := inside_residual isOpen_univ univ_nonempty (projected_finite u hdef (hd X hx) s)
  have fin : X.Finite := hz.subset (fun x h => ⟨h,Subsingleton.elim _ _⟩)
  refine ⟨Z,fun i => ⟨(hZ i).1,?_⟩,hcov⟩
  intro x hx y hy
  by_contra ne
  have hn : Z i ⊆ (Z i \ {x})ᶜ ∪ ({x} : Set (Space n))ᶜ := by
    intro z hz
    by_cases he : z = x
    · subst z
      exact Or.inl (fun h => h.2 rfl)
    exact Or.inr he
  obtain ⟨z,hz,h₁,h₂⟩ := (hZ i).2 _ _
    ((fin.subset (hZ i).1).sdiff).isClosed.isOpen_compl isClosed_singleton.isOpen_compl
    hn ⟨x,hx,fun h => h.2 rfl⟩ ⟨y,hy,Ne.symm ne⟩
  exact h₁ ⟨hz,h₂⟩

theorem zero_of_unary (u : Unary) : Parametrizes n w 0 := by
  intro A ha hd
  obtain ⟨l,h⟩ := point_cover u ha hd
  refine ⟨l,fun X hx H => ?_⟩
  obtain ⟨Z,hZ,hcov⟩ := h X hx
  let J := Features n 0 (side 0 w)
  let f : Space n → J → ℝ := powers H
  have pt (i : Fin l) : ∃ v : J → ℝ, (∀ j, |v j| ≤ 1) ∧
      ∀ x ∈ Z i, (∀ j, |f x j| ≤ 1) → v = f x := by
    by_cases e : ∃ x ∈ Z i, ∀ j, |f x j| ≤ 1
    · obtain ⟨x,hx,hb⟩ := e
      exact ⟨_,hb,fun _ hy _ => congrArg f ((hZ i).2 hx hy)⟩
    exact ⟨0,by simp,fun x hx hb => (e ⟨x,hx,hb⟩).elim⟩
  choose v hv hv' using pt
  refine ⟨fun i _ => v i,fun i => ?_,?_⟩
  · refine ⟨fun j _ _ => v i j,?_,fun _ _ => rfl,fun j _ _ _ _ => hv i j⟩
    intro j a ha x y hx hy t ht
    simpa using hasDerivAt_const t (v i j)
  intro x hx hb
  obtain ⟨i,hi⟩ := hcov x hx
  exact ⟨i,0,fun j => Fin.elim0 j,hv' i x hi hb⟩

theorem regular_point {X : Set (Space n)} (hs : X.Subsingleton) : Regular X := by
  refine ⟨hs.isPreconnected,fun x hx => ?_⟩
  have h : ∀ v : Space 0, cube v := fun _ i => Fin.elim0 i
  refine ⟨0,{v | cube v},fun _ => x,?_,cube_formula x,fun _ _ => analyticAt_const,
    fun _ _ => hx,0,h _,rfl,fun W hw => ?_⟩
  · simp [h]
  exact mem_of_superset self_mem_nhdsWithin fun y hy =>
    ⟨0,mem_of_mem_nhds hw,hs hx hy⟩

theorem point_family (h : ∀ X ∈ A, X.Subsingleton) : Family false A := by
  let I := Option (Fin n)
  let U := joint (parameters I) (vars n)
  let F := fun t : I → ℝ => {x : Space n | t none = 0 ∧ ∀ j, t (some j) = x j}
  refine ⟨I,inferInstance,F,?_,?_⟩
  · have e (i : I) : Expr false U (fun z => (z.1 i:ℂ)) := .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
    have g (j) : Expr false U (fun z => (z.2 j:ℂ)) := .var (Or.inr ⟨_,⟨j,rfl⟩,rfl⟩)
    apply Form.conj
    · simpa using Form.eq (e none) (.const 0)
    apply Form.all
    intro j
    simpa using Form.eq (e (some j)) (g j)
  intro X hx
  by_cases e : X.Nonempty
  · obtain ⟨x,hx'⟩ := e
    refine ⟨fun i => Option.elim i 0 x,?_⟩
    ext y
    change (0 = (0:ℝ) ∧ ∀ j, x j = y j) ↔ y ∈ X
    exact ⟨fun a => (funext a.2 : x = y) ▸ hx',fun a => ⟨rfl,congrFun (h X hx hx' a)⟩⟩
  refine ⟨fun _ => 1,?_⟩
  simp [F,not_nonempty_iff_eq_empty.mp e]

theorem nash_zero (u : Unary) (h : Family false A) (hd : ∀ X ∈ A, DimLE 0 X) :
    NashCover 0 A := by
  have ha : Family true A := by
    obtain ⟨I,iI,F,hf,hf'⟩ := h
    exact ⟨I,iI,F,hf.subst_input (by simp) id (fun _ h => .var h),hf'⟩
  obtain ⟨l,hl⟩ := point_cover u ha hd
  let B := {Z : Set (Space n) | Z.Subsingleton ∧ DimLE 0 Z}
  refine ⟨B,l,point_family (fun _ h => h.1),fun _ h => ⟨h.2,regular_point h.1⟩,?_⟩
  intro X hx
  obtain ⟨Z,hZ,hcov⟩ := hl X hx
  refine ⟨Z,fun i => ⟨⟨(hZ i).2,?_⟩,(hZ i).1⟩,hcov⟩
  intro s
  exact eq_empty_of_subset_empty ((interior_mono (image_mono (hZ i).1)).trans (hd X hx s).le)

end EAC.ResultI.Count.HP.Local
end
