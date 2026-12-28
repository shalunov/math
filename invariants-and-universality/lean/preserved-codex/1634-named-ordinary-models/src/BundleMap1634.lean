import SliceWords1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y W G K A D : ZFSet.{u}}

include U in
theorem bundle_map (wm : omega ∈ M) (y : Pow M omega Y) (m : W ∈ M)
    (w : Injects (prod grid omega) omega W) (gm : G ∈ M) (g : IsFunc (prod Y grid) Y G) :
    ∃ L ∈ M, IsFunc Y Y L ∧ ∀ x z, pair x z ∈ L → ∀ j ∈ grid, ∀ u,
      pair (pair x j) u ∈ G → SliceCode W z j = u := by
  have gr : grid ∈ M := U.prod wm wm
  let E := relation Y omega (fun x i => ∃ j ∈ grid, ∃ u ∈ Y, pair (pair x j) u ∈ G ∧
    ∃ n ∈ u, pair (pair j n) i ∈ W)
  have a := (two gm m).cons gr
  have v := (a.cons wm).cons y.1
  have em : E ∈ M := relation_mem U y.1 wm a (by space_def U v)
  obtain ⟨L,lm,f,h⟩ := word_map U y.1 wm y em
  refine ⟨_,lm,f,?_⟩
  intro x z t j s u q
  have p := pair_mem_prod.mp (f.1 t)
  have b := (pair_mem_prod.mp (g.1 q)).2
  apply ZFSet.ext
  intro n
  rw [SliceCode,mem_sep]
  constructor
  · rintro ⟨_,i,l,k⟩
    have o := (pair_mem_prod.mp (w.1.1 k)).2
    obtain ⟨_,_,_,_,_,_,l',_,r,k'⟩ := rel_mem.mp ((h _ _ t _ o).mp l)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (w.2 _ _ _ k k')
    exact func_single g l' q ▸ r
  intro r
  have e := ((y.2 _).mp b).2 r
  obtain ⟨i,k,_⟩ := w.1.2 _ (pair_mem_prod.mpr ⟨s,e⟩)
  have o := (pair_mem_prod.mp (w.1.1 k)).2
  exact ⟨e,_,(h _ _ t _ o).mpr (rel_mem.mpr ⟨p.1,o,j,s,u,b,q,_,r,k⟩),k⟩

def BundleLaw (Y W A D : ZFSet.{u}) :=
  IsFunc (prod Y Y) Y D ∧
  ∀ x ∈ Y, ∀ z ∈ Y, ∀ u, pair (pair x z) u ∈ D → ∀ n ∈ omega,
    n ∈ u ↔ ∃ k ∈ omega, pair (SliceCode W x (pair n k)) z ∈ A

include U in
theorem bundle_decoder (wm : omega ∈ M) (y : Pow M omega Y) (m : W ∈ M) (am : A ∈ M) :
    ∃ D ∈ M, BundleLaw Y W A D := by
  obtain ⟨L,lm,f,h⟩ := slices_map U wm y m
  have p := U.prod y.1 y.1
  have gr : grid ∈ M := U.prod wm wm
  let E := relation (prod Y Y) omega (fun t n => ∃ x ∈ Y, ∃ z ∈ Y, t = pair x z ∧
    ∃ k ∈ omega, ∃ j ∈ grid, j = pair n k ∧ ∃ u ∈ Y, pair (pair x j) u ∈ L ∧ pair u z ∈ A)
  have a := ((two lm am).cons gr).cons y.1
  have v := (a.cons wm).cons p
  have em : E ∈ M := relation_mem U p wm a (by space_def U v)
  obtain ⟨D,dm,d,q⟩ := word_map U p wm y em
  refine ⟨_,dm,d,?_⟩
  intro x i z b u h' n r
  rw [q _ _ h' _ r]
  constructor
  · intro l
    obtain ⟨_,_,_,_,_,_,e,k,s,_,j,rfl,u,_,p,t⟩ := rel_mem.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨_,s,(h _ i _ j _).mp p ▸ t⟩
  rintro ⟨k,s,t⟩
  have j : pair n k ∈ grid := pair_mem_prod.mpr ⟨r,s⟩
  have l := (h _ i _ j _).mpr rfl
  exact rel_mem.mpr ⟨pair_mem_prod.mpr ⟨i,b⟩,r,x,i,z,b,rfl,k,s,_,j,rfl,_,
    (pair_mem_prod.mp (f.1 l)).2,l,t⟩

end IU1634.Internal
