import GroundPairNames1794

/-! Cartesian products via names of pairs activated by one common
condition in the original filter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

def Cartesian (a b d : Obj.{u}) :=
  ∀ z, z ∈ d ↔ ∃ x ∈ a, ∃ y ∈ b, z.Equiv (pairSet x y)

namespace Context
variable (l : Context V C R g e k)
include l

set_option maxHeartbeats 2400000 in
theorem product_name (ha : a ∈ V) (na : IsName C a) (hb : b ∈ V) (nb : IsName C b) :
    ∃ d ∈ V, IsName C d ∧ Cartesian (evalAt C g a) (evalAt C g b) (evalAt C g d) := by
  obtain ⟨T,_,B,at',bt⟩ := l.bound ha hb
  have hc := l.c
  have hr := l.r
  have ht := B.t
  obtain ⟨L,hl,N,hn,get⟩ := pair_pool l.d hc ht
  obtain ⟨Z,hz,f⟩ := l.d.product hn hc
  have fm : Formula V (fun z : Obj.{u} => ∃ t ∈ N, ∃ p ∈ C, z.Equiv (pairSet t p) ∧
      ∃ x ∈ T, ∃ y ∈ T, PK L C x y t ∧ Refines C R a x p ∧ Refines C R b y p) := by
    unfold PK Double Refines
    ground_formula
  obtain ⟨d,hd,h⟩ := l.d.sep hz _ fm
  refine ⟨d,hd,intro_name ?_,fun z => ?_⟩
  · intro w hw
    obtain ⟨t,_,p,hp,ew,x,_,y,_,pk,⟨_,_,he,_⟩,_,_,he',_⟩ := ((h _).mp hw).2
    exact ⟨t,pk.name (child na he) (child nb he'),_,hp,ew⟩
  rw [eval_edge]
  constructor
  · rintro ⟨t,p,_,hp,he,ez⟩
    obtain ⟨v,_,q,_,ew,x,_,y,_,pk,⟨s,hs,ex,lx⟩,r,hrr,ey,ly⟩ := ((h _).mp he).2
    obtain ⟨ev,eq⟩ := groundPair_inj ew
    have hq := (PSet.Mem.congr_left eq).mp hp
    exact ⟨_,(eval_edge _ _ _ _).mpr ⟨_,_,hs,l.gen.2.2.1 _ hq _ hs lx,ex,.refl _⟩,
      _,(eval_edge _ _ _ _).mpr ⟨_,_,hrr,l.gen.2.2.1 _ hq _ hrr ly,ey,.refl _⟩,
      (ez.trans (eval_congr _ _ ev)).trans (pk.value l.gen)⟩
  · rintro ⟨u,hu,v,hv,ez⟩
    obtain ⟨x,r,hr',gr,ex,eu⟩ := (eval_edge _ _ _ _).mp hu
    obtain ⟨y,s,hs,gs,ey,ev⟩ := (eval_edge _ _ _ _).mp hv
    obtain ⟨p,hp,lx,ly⟩ := l.gen.2.2.2.1 _ gr _ gs
    have pc := PSet.subset_iff.mp l.gen.1 hp
    have xt := pair_down B.tr at' ex
    have yt := pair_down B.tr bt ey
    obtain ⟨t,ht',pk⟩ := get _ xt _ yt
    exact ⟨t,p,pc,hp,(h _).mpr ⟨(f _).mpr ⟨_,ht',_,pc,.refl _⟩,_,ht',_,pc,.refl _,
      _,xt,_,yt,pk,⟨_,hr',ex,lx⟩,_,hs,ey,ly⟩,
      (ez.trans (pairSet_congr eu ev)).trans (pk.value l.gen).symm⟩

theorem products (ha : a ∈ byNames V C g) (hb : b ∈ byNames V C g) :
    ∃ p ∈ byNames V C g, Cartesian a b p := by
  obtain ⟨x,hx,nx,ex⟩ := in_extension.mp ha
  obtain ⟨y,hy,ny,ey⟩ := in_extension.mp hb
  obtain ⟨p,hp,np,h⟩ := l.product_name hx nx hy ny
  refine ⟨_,in_extension.mpr ⟨_,hp,np,.refl _⟩,?_⟩
  simpa only [Cartesian,PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using h
end Context
end IU1794.Extension.Internal.Ordinary.Total
end
