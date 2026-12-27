import FiniteCatalog1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Size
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

theorem subsetRows (r : FiniteRows s) (h : Normalize.sub d s) : FiniteRows d := by
  classical
  obtain ⟨k,l,_,q⟩ := r
  let F := {i : Fin k // l i ∈ d}
  let b := (Fintype.equivFin F).symm
  refine ⟨_,fun j => l (b j).val,fun j => (b j).property,fun x hx => ?_⟩
  obtain ⟨i,u⟩ := q _ (h _ hx)
  let j : F := ⟨i,(PSet.Mem.congr_left u).mp hx⟩
  exact ⟨b.symm j,by simp only [Equiv.apply_symm_apply]; exact u⟩

theorem ordinalRows (N : Clock O) (down : ∀ n ∈ O, Normalize.sub n O) (hn : n ∈ O) :
    FiniteRows n := by
  obtain ⟨k,e⟩ := N.enum _ hn
  exact ⟨k,fun i => N.tick i.val,fun i => (ticks down e).mpr ⟨i,.refl _⟩,
    fun _ h => (ticks down e).mp h⟩

theorem graphRows (u : FiniteRows s) (fn : SetFunction s X f) : FiniteRows f := by
  obtain ⟨k,l,v,w⟩ := u
  choose z _ e using fun i => (fn.2 _ (v i)).1
  refine ⟨k,fun i => pairSet (l i) (z i),e,fun x hx => ?_⟩
  obtain ⟨y,hy,a,_,q⟩ := fn.1 _ hx
  obtain ⟨i,r⟩ := w _ hy
  exact ⟨i,q.trans (pairSet_congr r (unique fn ((shift r).mp ((PSet.Mem.congr_left q).mp hx))
    (e i)))⟩

theorem supportRows (N : Clock O) (down : ∀ n ∈ O, Normalize.sub n O)
    (r : FiniteIn V O s) : FiniteRows s := by
  obtain ⟨k,l,h,u⟩ := listSupport N down r
  refine ⟨k,fun i => l ⟨i⟩,fun i => h _,fun x hx => ?_⟩
  obtain ⟨⟨i⟩,e⟩ := u _ hx
  exact ⟨i,e⟩

theorem graphRep {C D : Catalog.{u}} (u : PairLaw C D M) (w : ListLaw (pairs C D) M)
    (r : FiniteRows s) (fn : SetFunction s X f) (hs : ∀ a ∈ s, C.rep M a)
    (hx : ∀ a ∈ X, D.rep M a) : (lists (pairs C D)).rep M f := by
  apply w _ (graphRows r fn)
  intro z hz
  obtain ⟨a,ha,b,hb,e⟩ := fn.1 _ hz
  exact (u _ _ (hs _ ha) (hx _ hb)).move e

end IU1795.Ordinary.Size
end
