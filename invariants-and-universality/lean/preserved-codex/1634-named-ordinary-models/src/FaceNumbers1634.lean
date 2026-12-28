import FaceSections1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t L : ZFSet.{u}}

def dropped (i : Fin 4) (x y z w : ZFSet.{u}) :=
  match i with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => w

theorem dropped_inj (i : Fin 4) {x y z w u v r s : ZFSet.{u}}
    (e : omitArg i x y z w = omitArg i u v r s) (l : dropped i x y z w = dropped i u v r s) :
    quad x y z w = quad u v r s := by
  match i with
  | 0 | 1 | 2 | 3 =>
    simp only [omitArg,tuple,quad,pair_inj,dropped] at *
    tauto

def SplitQuad (M e x y z w : ZFSet.{u}) :=
  ∃ p ∈ M, ∃ q ∈ M, p = pair z w ∧ q = pair y p ∧ e = pair x q

def TripleIs (M t x y z : ZFSet.{u}) := ∃ p ∈ M, p = pair y z ∧ t = pair x p

def Stamp (M L F n t i : ZFSet.{u}) :=
  pair t i ∈ L ∧ ∃ f ∈ M, pair t f ∈ F ∧ pair i n ∈ f

def IndexedFace (M L F : ZFSet.{u}) (i : Fin 4) (e n : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ w ∈ M, SplitQuad M e x y z w ∧
    ∃ t ∈ M, (match i with
    | 0 => TripleIs M t y z w
    | 1 => TripleIs M t x z w
    | 2 => TripleIs M t x y w
    | 3 => TripleIs M t x y z) ∧ Stamp M L F n t (dropped i x y z w)

include B in
theorem indexed_mem {F} (hc : c ∈ M) (hl : L ∈ M) (hf : F ∈ M) (i : Fin 4) :
    relation (quads c) omega (IndexedFace M L F i) ∈ M := by
  apply B.rel (B.space.prod hc (B.space.prod hc (B.space.prod hc hc))) B.nat
  match i with
  | 0 | 1 | 2 | 3 =>
    simp only [IndexedFace,SplitQuad,TripleIs,Stamp,dropped]
    internal_def

include B in
theorem indexed_iff {x y z w F n} (i : Fin 4) (hx : x ∈ M) (hy : y ∈ M)
    (hz : z ∈ M) (hw : w ∈ M) :
    IndexedFace M L F i (quad x y z w) n ↔
      Stamp M L F n (omitArg i x y z w) (dropped i x y z w) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,rfl,rfl,p⟩,t,_,a,k⟩
    simp only [quad,tuple,pair_inj] at p
    obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    have d : t = omitArg i x y z w := by
      match i with
      | 0 | 1 | 2 | 3 =>
        obtain ⟨_,_,rfl,rfl⟩ := a
        rfl
    exact d ▸ k
  intro q
  have r := B.space.pairing hz hw
  refine ⟨x,hx,y,hy,z,hz,w,hw,⟨_,r,_,B.space.pairing hy r,rfl,rfl,rfl⟩,_,?_,?_,q⟩
  · match i with
    | 0 => exact B.space.pairing hy r
    | 1 => exact B.space.pairing hx r
    | 2 => exact B.space.pairing hx (B.space.pairing hy hw)
    | 3 => exact B.space.pairing hx (B.space.pairing hy hz)
  match i with
  | 0 | 1 => exact ⟨_,r,rfl,rfl⟩
  | 2 => exact ⟨_,B.space.pairing hy hw,rfl,rfl⟩
  | 3 => exact ⟨_,B.space.pairing hy hz,rfl,rfl⟩

end IU1634.Internal
