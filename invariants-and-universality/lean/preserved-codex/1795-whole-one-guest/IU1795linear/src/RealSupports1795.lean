import OrdinaryScalarField1795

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

def Available (L : Line V N X) (f : Site W →₀ ℝ) :=
  ∀ i, ∃ a ∈ X, L.val a = f i

structure Presents (L : Line V N X) (v : S.{u}) (f : Site W →₀ ℝ) : Prop where
  available : Available L f
  atKey : ∀ i, ∀ a ∈ X, pairSet (rep i) a ∈ v ↔ f i ≠ 0 ∧ L.val a = f i

def Valid (ops : Operations L) (W v : S.{u}) := Sparse V O W X ops.zero v

theorem readVector (down : ∀ n ∈ O, Normalize.sub n O) (r : Valid ops W v) :
    ∃ f : Site W →₀ ℝ, Presents L v f := by
  classical
  obtain ⟨s,_,sub,fin,fn,nz⟩ := r
  obtain ⟨k,l,t,e⟩ := listSupport N down fin
  let I := Finset.univ.image fun i => pt (sub _ (t i))
  have one (i : Site W) : ∃ a ∈ X, (rep i ∈ s → pairSet (rep i) a ∈ v) ∧
      (rep i ∉ s → L.val a = 0) := by
    by_cases h : rep i ∈ s
    · obtain ⟨_,u,w⟩ := (fn.2 _ h).1
      exact ⟨_,u,fun _ => w,fun r => (r h).elim⟩
    exact ⟨_,ops.zeroIn,fun z => (h z).elim,fun _ => ops.atZero⟩
  choose a ha u w using one
  have inside (i : Site W) (h : L.val (a i) ≠ 0) : rep i ∈ s := Classical.byContradiction fun z => h (w i z)
  have cover (i) (h : L.val (a i) ≠ 0) : i ∈ I := by
    obtain ⟨j,p⟩ := e _ (inside i h)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,((ptEq _ (repMem i)).mpr p.symm).trans
      (ptRep i)⟩
  refine ⟨Finsupp.onFinset I (fun i => L.val (a i)) cover,⟨fun i => ⟨_,ha i,rfl⟩,
    fun i b hb => ?_⟩⟩
  change _ ↔ L.val (a i) ≠ 0 ∧ L.val b = L.val (a i)
  constructor
  · intro p
    have h := (typed fn p).1
    have eq := (L.eq hb (ha i)).mp (unique fn p (u i h))
    refine ⟨fun z => nz _ h ?_,eq⟩
    exact (PSet.Mem.congr_left (pairSet_congr (.refl _) ((L.eq ops.zeroIn hb).mpr
      (ops.atZero.trans (eq.trans z).symm)))).mpr p
  rintro ⟨h,l⟩
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) ((L.eq hb (ha i)).mpr l))).mpr
    (u _ (inside _ h))

theorem Presents.edge (r : Presents L v x₀) (h : a ∈ W) (hb : b ∈ X) :
    pairSet a b ∈ v ↔ x₀ (pt h) ≠ 0 ∧ L.val b = x₀ (pt h) :=
  (shift (repPt h).symm).trans (r.atKey _ _ hb)

theorem sameValue (u : Presents L v x₀) (r : Presents L w y₀) (h : v.Equiv w) :
    x₀ = y₀ := by
  ext i
  by_cases z : x₀ i = 0
  · by_cases t : y₀ i = 0
    · exact z.trans t.symm
    obtain ⟨a,ha,g⟩ := r.available i
    exact ((((u.atKey _ _ ha).mp ((PSet.Mem.congr_right h).mpr
      ((r.atKey _ _ ha).mpr ⟨t,g⟩))).1) z).elim
  obtain ⟨a,ha,g⟩ := u.available i
  exact g.symm.trans ((r.atKey _ _ ha).mp ((PSet.Mem.congr_right h).mp
    ((u.atKey _ _ ha).mpr ⟨z,g⟩))).2

end IU1795.Ordinary.Linear
end
