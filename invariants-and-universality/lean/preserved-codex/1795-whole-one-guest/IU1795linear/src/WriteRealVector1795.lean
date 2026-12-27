import RealSupports1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Linear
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

theorem writeVector (R₁ : Rules c W N) (ops : Operations L) (u : Available L x₀) :
    ∃ v ∈ V, Valid ops W v ∧ Presents L v x₀ := by
  classical
  obtain ⟨s,hs,mem,g,hg,inj,sur⟩ := putCount R₁ x₀.support
  have sub (x) (hx : x ∈ s) : x ∈ W := by
    obtain ⟨i,_,p⟩ := mem.1 _ hx
    exact (PSet.Mem.congr_left p).mpr (repMem i)
  choose a ha r using u
  obtain ⟨P,hp,q⟩ := c.prod R₁.inside L.inside
  let k := x₀.support.card
  let b := x₀.support.equivFin.symm
  let f (j : Digit.{u} k) := (b j.down).val
  obtain ⟨v,hv,_,_,w⟩ := rowSupport N c L.omega R₁.down hp
    (fun j => pairSet (rep (f j)) (a (f j)))
    (fun j => (prodPair q).mpr ⟨repMem _,ha _⟩)
  have edge (i) (hi : i ∈ x₀.support) : pairSet (rep i) (a i) ∈ v := by
    let t : x₀.support := ⟨i,hi⟩
    apply (w _).mpr
    refine ⟨⟨b.symm t⟩,?_⟩
    simp only [f,Equiv.apply_symm_apply]
    exact .refl _
  have read (x) (hx : x ∈ W) (y) (hy : y ∈ X) :
      pairSet x y ∈ v ↔ x₀ (pt hx) ≠ 0 ∧ L.val y = x₀ (pt hx) := by
    constructor
    · intro t
      obtain ⟨j,u⟩ := (w _).mp t
      obtain ⟨l,m⟩ := groundPair_inj u
      have eq := ((ptEq hx (repMem (f j))).mpr l).trans (ptRep _)
      rw [eq]
      exact ⟨Finsupp.mem_support_iff.mp (b j.down).property,((L.eq hy (ha _)).mp m).trans (r _)⟩
    rintro ⟨ne,t⟩
    exact (PSet.Mem.congr_left (pairSet_congr (repPt hx).symm
      ((L.eq hy (ha _)).mpr (t.trans (r _).symm)))).mpr (edge _ (Finsupp.mem_support_iff.mpr ne))
  have fn : SetFunction s X v := by
    constructor
    · intro z hz
      obtain ⟨j,e⟩ := (w _).mp hz
      exact ⟨_,mem.2 _ (b j.down).property,_,ha _,e⟩
    intro x hx
    have key := sub _ hx
    have ne := Finsupp.mem_support_iff.mp ((mem.mem (pt key)).mp
      ((PSet.Mem.congr_left (repPt key)).mpr hx))
    exact ⟨⟨_,ha _,(read _ key _ (ha _)).mpr ⟨ne,r _⟩⟩,fun _ hy _ hz p q =>
      (L.eq hy hz).mpr (((read _ key _ hy).mp p).2.trans ((read _ key _ hz).mp q).2.symm)⟩
  refine ⟨_,hv,⟨_,hs,sub,⟨_,N.mem _,_,hg,inj.1,sur⟩,fn,?_⟩,fun i => ⟨_,ha i,r i⟩,?_⟩
  · intro x hx z
    have h := (read _ (sub _ hx) _ ops.zeroIn).mp z
    exact h.1 (h.2.symm.trans ops.atZero)
  intro i y hy
  simpa only [ptRep] using read _ (repMem i) _ hy

end IU1795.Ordinary.Linear
end
