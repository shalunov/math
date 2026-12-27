import PrintedPredicates1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

variable {J Y H l p q : S.{u}} {flag : Bool}

theorem Transfers.guest (t : Transfers s T Y) (h : Here.guest s Y K X e m r o D Z) :
    Here.omittedGuest s T K X e m r o D Z := by
  obtain ⟨a,b,c,d,u,v,w⟩ := h
  exact ⟨a,b,c,d,u,v,t _ _ _ w⟩

theorem Transfers.prime (t : Transfers s T Y) {n : ℕ} (h : Here.primeGuest s n Y K) :
    Here.elementary s n T K := by
  obtain ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,g,z⟩ := h
  exact ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,t.guest g,z⟩

theorem Transfers.real (t : Transfers s T Y) (h : Here.realGuest s X l f a b p Y K q) :
    Here.banach s X l f a b p T K q := by
  obtain ⟨_,i,_,j,_,k,_,d,_,u,_,v,_,w,_,y,_,z,g,r⟩ := h
  exact ⟨_,i,_,j,_,k,_,d,_,u,_,v,_,w,_,y,_,z,t.guest g,r⟩

theorem removeTags (c : Frame s.V s.m) (hj : J ∈ s.V)
    (choose : Selects s ((tagging B κ).test s))
    (h : Here.presented s (segment M κ) H J) :
    Here.oneGuest s (segment M κ) H J := by
  obtain ⟨_,x,_,l,_,f,_,a,_,b,_,p,field,all⟩ := h
  refine ⟨_,x,_,l,_,f,_,a,_,b,_,p,field,fun _ ht hosts sm => ?_⟩
  obtain ⟨_,hy,fam,r,t⟩ := presentHosts c choose hj ht hosts sm
  obtain ⟨⟨boo,prime⟩,real⟩ := all _ hy fam r
  exact ⟨t.prime boo,fun n hn => t.prime (prime n hn),fun _ i q => t.real (real _ i q)⟩

theorem readPowers (h : ∃ y ∈ s.V, FullSubsets s.V a y ∧ SetBijection s.V b y) :
    Here.powers s a b := by
  obtain ⟨y,hy,p,u⟩ := h
  refine ⟨y,hy,fun i hi => (p _ hi).trans ?_,u⟩
  exact ⟨fun sub _ j => PSet.subset_iff.mp sub j,fun sub => PSet.subset_iff.mpr (fun {_} j => sub _ j)⟩

theorem readCardinals (h : OneGuest M s.V κ θ)
    (u : flag = true → SetInitial s.V (segment M θ)) :
    Here.cardinals s flag (segment M κ) (segment M θ) (segment M (2 ^ κ)) := by
  exact ⟨h.1.initial,h.1.minimum,fun _ j => PSet.subset_iff.mp h.1.strict.1 j,
    h.1.strict.2,readPowers h.2.1,readPowers h.1.subsets,u⟩

/-- No input choice function, metric roster, carrier bound or common
cardinality for all translates is part of the host-list hypothesis. -/
theorem readPrinted (c : Frame s.V s.m) (choose : Selects s ((tagging B κ).test s))
    (ownJ : Own M (ord B (2 ^ κ))) (h : OneGuest M s.V κ θ)
    (u : flag = true → SetInitial s.V (segment M θ)) :
    Here.printed s flag (segment M κ) (segment M θ) (segment M (2 ^ κ)) :=
  ⟨readCardinals h u,removeTags c (s.internal (s.ordinal _ ownJ)) choose (presentedResult c h)⟩

end IU1795.Forcing
end
