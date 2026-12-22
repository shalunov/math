module
public import StrictInitialMove14

@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {W V : Set (Point n)} {X : Set (Vec n)} {R : Point n → Prop}

theorem zero_trop (hne : W.Nonempty) (hc : ∀ p ∈ W, Torus p.2) : 0 ∈ Trop W := by
  obtain ⟨p,hp⟩ := hne
  intro m a _ c hn rel i
  suffices ∃ j, j ≠ i by
    obtain ⟨j,hj⟩ := this
    exact ⟨j,hj,by simp [wt]⟩
  by_contra! h
  have eq := rel p hp
  rw [Finset.sum_eq_single i (by intro j _ hj; exact (hj (h j)).elim)
    (by simp)] at eq
  have hchi : chi (a i) p.2 ≠ 0 := mon_torus (fun _ : Fin 1 => a i) (hc p hp) 0
  exact (mul_ne_zero (hn i) hchi) eq

/-- Any character constant on the toric projection yields a homogeneous
linear equation on the *literal* tropicalization (all Laurent relations). -/
theorem character_annihilates {a : Row n} (hn : a ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hh : ∀ p ∈ W, chi a p.2 = c) {w : Fin n → ℝ} (hw : w ∈ Trop W) :
    wt a w = 0 := by
  let r : Fin 2 → Row n := ![a,0]
  let coeff : Fin 2 → ℂ := ![1,-c]
  have inj : Function.Injective r := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [r]
  have nz (i : Fin 2) : coeff i ≠ 0 := by fin_cases i <;> simp [coeff,hc]
  have rel (p : Point n) (hp : p ∈ W) : ∑ i, coeff i * chi (r i) p.2 = 0 := by
    have hz : chi (0 : Row n) p.2 = 1 := by simp [chi]
    simp [Fin.sum_univ_two,r,coeff,hh p hp,hz]
  have dom := hw 2 r inj coeff nz rel
  have h0 := dom 0
  have h1 := dom 1
  obtain ⟨j,hj,hle⟩ := h0
  obtain ⟨k,hk,hge⟩ := h1
  have ej : j = 1 := by fin_cases j <;> simp_all
  have ek : k = 0 := by fin_cases k <;> simp_all
  subst j
  subst k
  apply le_antisymm <;> first | simpa [r,wt] using hle | simpa [r,wt] using hge

/-- An irreducible toric projection of coordinate dimension zero is a point. -/
theorem torus_fixed (hW : Irred W) (hd : ¬ AtLeast W Prod.snd 1) :
    ∃ y : Vec n, ∀ p ∈ W, p.2 = y := by
  classical
  obtain ⟨p₀,hp₀⟩ := hW.1
  refine ⟨p₀.2,?_⟩
  intro p hp
  funext i
  by_contra hij
  have spread (c : ℂ) : ∃ p ∈ W, p.2 i ≠ c := by
    by_cases he : p₀.2 i = c
    · exact ⟨p,hp,he ▸ hij⟩
    · exact ⟨p₀,hp₀,he⟩
  let T := (fun p : Point n => p.2 i) '' W
  have hinf : T.Infinite := by
    intro hfin
    let f := fun (c : ℂ) (x : Coord n → ℂ) => x (.inr i) - c
    obtain ⟨p,hp,hh⟩ := avoid_finite hW f (fun c => (Poly.x _).sub (Poly.c c))
      (fun c => by obtain ⟨q,hq,he⟩ := spread c; exact ⟨q,hq,sub_ne_zero.mpr he⟩) hfin.toFinset
    exact hh (p.2 i) (hfin.mem_toFinset.mpr ⟨p,hp,rfl⟩) (sub_self _)
  apply hd
  refine ⟨⟨fun _ => i,fun _ _ _ => Subsingleton.elim ..⟩,?_⟩
  intro f hf hz y
  have h := (hf.path (fun t _ => t) (fun _ => UP.x)).ext_on (UP.c 0) hinf
    (by rintro _ ⟨p,hp,rfl⟩; exact hz p hp)
  have e : y = fun _ => y 0 := funext fun j => congrArg y (Subsingleton.elim _ _)
  exact e ▸ h (y 0)

theorem wt_one (w : Fin n → ℝ) (i : Fin n) : wt ((1 : Rows n n) i) w = w i := by
  simp [wt,Matrix.one_apply]

theorem trop_zero_of_dim (hc : ClosedG W) (hW : Irred W) (hD : ¬ AtLeast W Prod.snd 1) :
    Trop W = {0} := by
  classical
  obtain ⟨p₀,hp⟩ := hW.1
  obtain ⟨y,hy⟩ := torus_fixed hW hD
  ext w
  constructor
  · intro hw
    apply Set.mem_singleton_iff.mpr
    funext i
    have hi : ((1 : Rows n n) i) ≠ 0 := by
      intro h
      simpa [Matrix.one_apply] using congrFun h i
    have hc' : y i ≠ 0 := (congrFun (hy p₀ hp) i) ▸ hc.1 _ hp i
    have hchi (p : Point n) (hp' : p ∈ W) : chi ((1 : Rows n n) i) p.2 = y i :=
      (congrFun (mon_one p.2) i).trans (congrFun (hy p hp') i)
    exact (wt_one w i).symm.trans (character_annihilates hi hc' hchi hw)
  · rintro rfl
    exact zero_trop hW.1 hc.1

theorem full_initial {X : Set (Vec n)} (h : ClosedPrime X) (lo : AtLeast X id n) : X = univ := by
  obtain ⟨s,hs⟩ := lo
  let e := Equiv.ofBijective s ⟨s.injective,Finite.surjective_of_injective s.injective⟩
  apply Set.eq_univ_of_forall
  intro z
  apply h.2.1
  intro f hf hzero
  have H := hs _ (hf.comp (fun y i => y (e.symm i)) (fun _ => Poly.x _)) (by
    intro x hx
    change f (fun i => x (e (e.symm i))) = 0
    simpa using hzero x hx) (fun i => z (e i))
  simpa using H

theorem regular_flat_zero {W : Set (Point 2)} (hz : Trop W = {0}) :
    (0 : Fin 2 → ℝ) ∈ RegularFlat W 1 := by
  refine ⟨hz ▸ Set.mem_singleton 0,Eventually.of_forall ?_⟩
  intro z
  rw [hz,Set.mem_singleton_iff]
  simp only [wt_one]
  exact ⟨fun e i => congrFun e i,fun h => funext h⟩

/-- The zero-dimensional toric-fibre branch from the ordinary selector,
with the actual regular flat and inverse sheet. -/
theorem ordinary_two {W V : Set (Point 2)} {X : Set (Vec 2)} {R : Point 2 → Prop}
    (w : FiberModel V R W) (x : InitialComponent V X) :
    GoodDirection W X ∧ OrdinarySheet W X := by
  have hdim : ¬AtLeast W Prod.snd 1 := w.codim.2
  have hreg := regular_flat_zero (trop_zero_of_dim w.closed w.irred hdim)
  have ex : X = univ := full_initial x.2.1 x.2.2.2.1
  have indep : Indep (1 : Rows 2 2) := fun z => ⟨z,add_one z⟩
  have dom : Dominant X (addMap (1 : Rows 2 2)) := by
    intro f hf h y
    simpa using h y (ex ▸ Set.mem_univ y)
  refine ⟨⟨1,indep,dom,0,hreg⟩,1,indep,dom,univ,isOpen_univ,id,?_,univ,Set.univ_nonempty,isOpen_univ,?_⟩
  · intro u _
    refine ⟨analyticAt_id,ex ▸ Set.mem_univ u,add_one _,?_⟩
    exact Eventually.of_forall fun q => add_one q
  · intro v _
    refine ⟨Set.mem_univ _,?_⟩
    convert (subset_closure hreg) using 1
    congr 1
    funext i
    simp

end EAC.ResultI.StrictCone
end
