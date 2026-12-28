import TransferGuests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y I E W x j L : ZFSet.{u}}

include U in
theorem word_map (im : I ∈ M) (wm : omega ∈ M) (y : Pow M omega Y) (em : E ∈ M) :
    ∃ F ∈ M, IsFunc I Y F ∧ ∀ x z, pair x z ∈ F → ∀ n ∈ omega, n ∈ z ↔ pair x n ∈ E := by
  let F := relation I Y (fun x z => ∀ n ∈ omega, n ∈ z ↔ pair x n ∈ E)
  have p := two wm em
  have v := (p.cons y.1).cons im
  have fm : F ∈ M := relation_mem U im y.1 p (by space_def U v)
  refine ⟨F,fm,⟨fun _ t => (mem_sep.mp t).1,?_⟩,fun _ _ t => (rel_mem.mp t).2.2⟩
  intro x a
  have q := two (U.down im a) em
  let z := ZFSet.sep (fun n => pair x n ∈ E) omega
  have zm : z ∈ M := coded U wm q (by space_def U q)
  refine ⟨z,rel_mem.mpr ⟨a,(y.2 _).mpr ⟨zm,fun _ t => (mem_sep.mp t).1⟩,
    fun _ u => mem_sep.trans (and_iff_right u)⟩,?_⟩
  intro z' t
  obtain ⟨_,k,e⟩ := rel_mem.mp t
  apply ZFSet.ext
  intro n
  rw [show n ∈ z ↔ _ from mem_sep]
  exact ⟨fun h => ⟨((y.2 _).mp k).2 h,(e _ (((y.2 _).mp k).2 h)).mp h⟩,
    fun h => (e _ h.1).mpr h.2⟩

def SliceCode (W x j : ZFSet.{u}) :=
  ZFSet.sep (fun n => ∃ i ∈ x, pair (pair j n) i ∈ W) omega

def Slices (Y W L : ZFSet.{u}) :=
  IsFunc (prod Y grid) Y L ∧
  ∀ x ∈ Y, ∀ j ∈ grid, ∀ z, pair (pair x j) z ∈ L ↔ z = SliceCode W x j

include U in
theorem slices_map (wm : omega ∈ M) (y : Pow M omega Y) (m : W ∈ M) :
    ∃ L ∈ M, Slices Y W L := by
  have g : grid ∈ M := U.prod wm wm
  have p := U.prod y.1 g
  let E := relation (prod Y grid) omega (fun t n => ∃ x ∈ Y, ∃ j ∈ grid, t = pair x j ∧
    ∃ i ∈ x, pair (pair j n) i ∈ W)
  have a := (two y.1 g).cons m
  have v := (a.cons wm).cons p
  have em : E ∈ M := relation_mem U p wm a (by space_def U v)
  obtain ⟨L,lm,f,h⟩ := word_map U p wm y em
  refine ⟨_,lm,f,?_⟩
  intro x i j s z
  have q := pair_mem_prod.mpr ⟨i,s⟩
  obtain ⟨r,t,_⟩ := f.2 _ q
  suffices e : r = SliceCode W x j from
    ⟨fun l => (func_single f l t).trans e,fun l => (l.trans e.symm) ▸ t⟩
  apply ZFSet.ext
  intro n
  rw [SliceCode,mem_sep]
  constructor
  · intro u
    have k := ((y.2 _).mp (pair_mem_prod.mp (f.1 t)).2).2 u
    obtain ⟨_,_,_,_,_,_,e,b⟩ := rel_mem.mp ((h _ _ t n k).mp u)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨k,b⟩
  rintro ⟨k,b⟩
  exact (h _ _ t n k).mpr (rel_mem.mpr ⟨q,k,x,i,j,s,rfl,b⟩)

end IU1634.Internal
