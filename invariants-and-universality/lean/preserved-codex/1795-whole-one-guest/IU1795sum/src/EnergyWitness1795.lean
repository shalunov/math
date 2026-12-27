import EnergyReadback1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}

open IU179.Packing
variable {p : S.{u}} {q : ℝ} (D₁ : Coordinates R₁ ops U)

theorem writeEnergy (hv : v ∈ U) (hp : p ∈ X) (hq : 2 < q) (eq : L.val p = q/2)
    (s : Finset (Finset (Site W))) (adm : Admissible (allowed R₁) s)
    (used : ∀ l ∈ s, l.Nonempty) :
    ∃ t ∈ X, Price R₁ ops v p t ∧
      L.val t = energy q s (squares (normAddGroupNorm ℝ) (rate R₁) (D₁.val v)) := by
  classical
  let e := s.equivFin.symm
  let l (i) := (e i).val
  have inj : Function.Injective l := fun _ _ u => e.injective (Subtype.ext u)
  have own (i) : l i ∈ s := (e i).property
  have full : Finset.univ.image l = s := by
    ext t
    rw [Finset.mem_image]
    exact ⟨fun ⟨i,_,u⟩ => u ▸ own i,fun h => ⟨e.symm ⟨t,h⟩,Finset.mem_univ _,
      by simp only [l,Equiv.apply_symm_apply]⟩⟩
  choose d hd mem num using fun i => putCount R₁ (l i)
  have sub (i) : Normalize.sub (d i) W := by
    intro x hx
    obtain ⟨_,_,r⟩ := (mem i).1 _ hx
    exact (PSet.Mem.congr_left r).mpr (repMem _)
  obtain ⟨P,hP,power⟩ := c.power R₁.inside
  obtain ⟨g,hg,fn,edge⟩ := clockGraph (N := N) c R₁.omega R₁.down hP (.refl _) d
    (fun i => (power _ (hd i)).mpr (PSet.subset_iff.mpr (sub i)))
  have dr : Relation c (Term R₁ ops v p g) := fun a b =>
    termD R₁ ops (con c (c.down D₁.inside hv)) (con c (c.down L.inside hp)) (con c hg) a b
  have put (i : Fin s.card) : ∃ t ∈ X, Term R₁ ops v p g (N.tick i.val) t ∧
      L.val t = singleTerm R₁ q (D₁.val v) (l i) := by
    obtain ⟨n,hn,b,_,good,cover⟩ := adm.1 _ (own i)
    have sm : Normalize.sub (d i) b := by
      intro y hy
      obtain ⟨a,ha,u⟩ := (mem i).1 _ hy
      exact (PSet.Mem.congr_left u).mpr (cover a ha)
    have piece := R₁.shrink _ _ good _ (hd i) sm
    obtain ⟨t,ht,u,r⟩ := writePower D₁ hv hn piece (hd i) (mem i) (num i) hp hq eq
    obtain ⟨x,hx⟩ := used _ (own i)
    refine ⟨_,ht,⟨_,hd i,edge i,sub i,⟨_,(mem i).2 _ hx,repMem x⟩,?_,_,hn,piece,u⟩,r⟩
    intro j _ ne y _ f a ha z
    obtain ⟨k,hk⟩ := (ticks R₁.down (N := N) (.refl (N.tick s.card))).mp (typed fn f).1
    have dis := adm.2 (own i) (own k) (fun h => ne ((inj h).symm ▸ hk))
    have m := unique fn ((shift hk).mp f) (edge k)
    obtain ⟨r,hr,g⟩ := (mem i).1 _ ha
    exact Finset.disjoint_left.mp dis hr
      (((mem k).mem r).mp ((PSet.Mem.congr_left g).mp ((PSet.Mem.congr_right m).mp z)))
  obtain ⟨t,ht,h,u⟩ := sumOverWrite ops c R₁.down (.refl _) dr put
  refine ⟨_,ht,⟨_,N.mem _,_,hg,h⟩,u.trans ?_⟩
  conv => rhs; rw [← full,energy,Finset.sum_image inj.injOn]
  rfl

end IU1795.Ordinary.Total
end
