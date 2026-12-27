import SelectingHosts1795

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

theorem targetCongr {A C H U W Y : S.{u}} (x : A.Equiv U) (l : C.Equiv W) (t : H.Equiv Y) :
    Here.embedding s X m o A C H f ↔ Here.embedding s X m o U W Y f := by
  simp only [Here.embedding,Here.inject,Here.function,Here.op,
    PSet.Mem.congr_right x,PSet.Mem.congr_right l,PSet.Mem.congr_right t]

def Transfers (s : Scene M B) (T Y : S.{u}) :=
  ∀ X m o, Here.omits s Y X m o → Here.excluded s T X m o

theorem transferred {Y : S.{u}} (t : ∀ z ∈ T, ∃ y ∈ Y, Here.tag s z y K) :
    Transfers s T Y := by
  intro X m o omitY z hz Q _ i _ j _ k _ w _ plain f hf emb
  obtain ⟨y,hy,A,hA,u,hu,v,hv,r,hr,b,hb,d,hd,code,row,_⟩ := t _ hz
  have e := groundPair_inj (PSet.Equiv.trans (PSet.Equiv.symm plain) code)
  have l := groundPair_inj e.2
  have cast := targetCongr (s := s) (X := X) (m := m) (o := o) (f := f)
    (groundPair_inj e.1).1 (groundPair_inj l.1).1 l.2
  exact omitY y hy A hA u hu v hv r hr b hb d hd row f hf (cast.mp emb)

theorem presentHosts (c : Frame s.V s.m) (choose : Selects s ((tagging B κ).test s))
    {J : S.{u}} (hj : J ∈ s.V) (ht : T ∈ s.V) (h : Here.hosts s T (segment M κ))
    (l : shorter s.V T J) :
    ∃ Y ∈ s.V, Here.family s Y (segment M κ) ∧ shorter s.V Y J ∧ Transfers s T Y := by
  obtain ⟨Y,hy,f,hf,fn,r⟩ := choose T ht (hasTag c h)
  obtain ⟨W,hw,sm,mem⟩ := shortImage c hj ht hy hf fn l
  refine ⟨W,hw,?_,sm,transferred (K := segment M κ) ?_⟩
  · intro y h
    obtain ⟨j,_,i,t⟩ := (mem y).mp h
    have u : Here.tag s _ y (segment M κ) := r _ i _ j t
    obtain ⟨_,a,_,b,_,d,_,e,_,o,_,v,_,z,k⟩ := u
    exact ⟨_,a,_,b,_,d,_,e,_,o,_,v,z,k⟩
  intro z hz
  obtain ⟨y,j,e⟩ := (fn.2 z hz).1
  exact ⟨y,(mem y).mpr ⟨j,z,hz,e⟩,r _ hz _ j e⟩

end IU1795.Forcing
end
