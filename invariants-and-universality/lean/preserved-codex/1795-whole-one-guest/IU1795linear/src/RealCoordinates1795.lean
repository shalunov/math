import WriteRealVector1795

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

theorem subVector (ha : Valid ops W v) (r : Presents L v x₀) (u : Presents L w x₀) :
    Normalize.sub v w := by
  obtain ⟨_,_,sub,_,fn,_⟩ := ha
  intro z hz
  obtain ⟨a,h,b,hb,p⟩ := fn.1 _ hz
  exact (PSet.Mem.congr_left p).mpr ((u.edge (sub _ h) hb).mpr
    ((r.edge (sub _ h) hb).mp ((PSet.Mem.congr_left p).mp hz)))

structure Coordinates (R₁ : Rules c W N) (ops : Operations L) (U : S.{u}) where
  inside : U ∈ V
  all : ∀ v, v ∈ U ↔ v ∈ V ∧ Valid ops W v
  val : S.{u} → Site W →₀ ℝ
  read : ∀ v ∈ U, Presents L v (val v)
  same : ∀ v ∈ U, ∀ w ∈ U, v.Equiv w ↔ val v = val w
  realize : ∀ x : Site W →₀ ℝ, Available L x → ∃ v ∈ U, val v = x

theorem coordinates (R₁ : Rules c W N) (ops : Operations L) :
    ∃ U, ∃ D : Coordinates R₁ ops U, ∃ E ∈ V, Injection W U E ∧
      ∀ x, ∀ hx : x ∈ W, ∀ v, pairSet x v ∈ E → D.val v = Finsupp.single (pt hx) 1 := by
  classical
  have ne : ¬ops.zero.Equiv ops.one := by
    intro h
    have e := (L.eq ops.zeroIn ops.oneIn).mp h
    rw [ops.atZero,ops.atOne] at e
    exact zero_ne_one e
  obtain ⟨U,hu,all,E,he,inj,sp⟩ :=
    storage N c L.omega R₁.down R₁.inside _ L.inside _ ops.zeroIn _ ops.oneIn ne
  have ok (v) (h : v ∈ U) : Valid ops W v := ((all _).mp h).2
  have existsVal (v) : ∃ f : Site W →₀ ℝ, v ∈ U → Presents L v f := by
    by_cases h : v ∈ U
    · obtain ⟨f,p⟩ := readVector R₁.down (ok _ h)
      exact ⟨_,fun _ => p⟩
    exact ⟨0,fun u => (h u).elim⟩
  choose val read using existsVal
  have eq (v) (hv : v ∈ U) (w) (hw : w ∈ U) : v.Equiv w ↔ val v = val w := by
    refine ⟨sameValue (read _ hv) (read _ hw),fun h => ?_⟩
    have u := read _ hv
    rw [h] at u
    exact PSet.Mem.ext fun i => ⟨subVector (ok _ hv) u (read _ hw) i,
      subVector (ok _ hw) (read _ hw) u i⟩
  have realize (x) (h : Available L (W := W) x) : ∃ v ∈ U, val v = x := by
    obtain ⟨v,hv,t,u⟩ := writeVector R₁ ops h
    have b := (all _).mpr ⟨hv,t⟩
    exact ⟨_,b,sameValue (read _ b) u (.refl _)⟩
  refine ⟨U,⟨hu,all,val,read,eq,realize⟩,E,he,inj,fun x hx v h => ?_⟩
  have hv := (typed inj.1 h).2
  have u := (sp _ hx _ hv).mp h
  change val v = _
  ext i
  by_cases t : i = pt hx
  · subst i
    rw [Finsupp.single_eq_same]
    exact (((read _ hv).edge hx ops.oneIn).mp u.1).2.symm.trans ops.atOne
  rw [Finsupp.single_eq_of_ne t]
  by_contra g
  obtain ⟨a,ha,d⟩ := (read _ hv).available i
  have q := (groundPair_inj (u.2 _ (((read _ hv).atKey i _ ha).mpr ⟨g,d⟩))).1
  exact t ((ptRep i).symm.trans ((ptEq _ hx).mpr q))

end IU1795.Ordinary.Linear
end
