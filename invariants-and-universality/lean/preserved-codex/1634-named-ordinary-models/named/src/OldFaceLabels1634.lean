import CohenPostprocess1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {U N I K A D : ZFSet.{u}}

/-- The host and the guests belong to N. The entire tuple of labels must
already belong to U. On the diagonal this is exactly the original interface. -/
def FourLabelsIn (U N K A : ZFSet.{u}) :=
  A ∈ N ∧ IsFunc (quads K) K A ∧
    ∀ H ∈ N, IsFunc (quads K) K H →
    ∃ L : Fin 4 → ZFSet.{u}, quad (L 0) (L 1) (L 2) (L 3) ∈ U ∧
      (∀ i, L i ∈ U ∧ IsFunc (triples K) K (L i)) ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K, ∀ s ∈ K, ∀ x : Fin 4 → ZFSet.{u},
        (∀ i, pair (omitArg i p q r s) (x i) ∈ L i) →
        ∀ y, pair (quad p q r s) y ∈ H ↔ pair (quad (x 0) (x 1) (x 2) (x 3)) y ∈ A

theorem four_interface : UniversalFour N K ↔ ∃ A, FourLabelsIn N N K A := Iff.rfl

theorem FourLabelsIn.weaken (h : FourLabelsIn U N K A) (inc : U ⊆ N) :
    UniversalFour N K := by
  refine ⟨A,h.1,h.2.1,?_⟩
  intro Y y f
  obtain ⟨L,m,t,e⟩ := h.2.2 Y y f
  exact ⟨L,inc m,fun i => ⟨inc (t i).1,(t i).2⟩,e⟩

def ApplyTable (I K A D : ZFSet.{u}) :=
  relation I K (fun i y => ∃ z ∈ K, pair i z ∈ A ∧ pair z y ∈ D)

theorem apply_table (w : Space N) (im : I ∈ N) (km : K ∈ N)
    (am : A ∈ N) (f : IsFunc I K A) (dm : D ∈ N) (d : IsFunc K K D) :
    ApplyTable I K A D ∈ N ∧ IsFunc I K (ApplyTable I K A D) ∧
    ∀ i z, pair i z ∈ A → ∀ y, pair i y ∈ ApplyTable I K A D ↔ pair z y ∈ D := by
  unfold ApplyTable
  have p := two am dm
  have t := (p.cons km).cons im
  refine ⟨relation_mem w im km p (by space_def w t),⟨fun _ a => (mem_sep.mp a).1,?_⟩,?_⟩
  · intro i b
    obtain ⟨z,q,_⟩ := f.2 i b
    have l := (pair_mem_prod.mp (f.1 q)).2
    obtain ⟨y,e,_⟩ := d.2 z l
    refine ⟨y,rel_mem.mpr ⟨b,(pair_mem_prod.mp (d.1 e)).2,z,l,q,e⟩,?_⟩
    intro y' a
    obtain ⟨_,_,_,_,q',e'⟩ := rel_mem.mp a
    exact func_single d (func_single f q' q ▸ e') e
  intro i z a y
  obtain ⟨b,l⟩ := pair_mem_prod.mp (f.1 a)
  constructor
  · intro e
    obtain ⟨_,_,_,_,q,r⟩ := rel_mem.mp e
    exact func_single f q a ▸ r
  exact fun e => rel_mem.mpr ⟨b,(pair_mem_prod.mp (d.1 e)).2,z,l,a,e⟩

theorem OldTables.transfer_four (h : OldTables U N (quads K) K D)
    (w : Space N) (inc : U ⊆ N) (km : K ∈ N) (host : FourLabelsIn U U K A) :
    FourLabelsIn U N K (ApplyTable (quads K) K A D) := by
  have im := w.prod km (w.prod km (w.prod km km))
  obtain ⟨am,f,r⟩ := apply_table w im km (inc host.1) host.2.1 h.1 h.2.1
  refine ⟨am,f,?_⟩
  intro Y y g
  obtain ⟨C,m,c,t⟩ := h.2.2 Y y g
  obtain ⟨L,l,o,e⟩ := host.2.2 C m c
  refine ⟨L,l,o,?_⟩
  intro a b p q u v i j x z y
  have b' : quad a p u i ∈ quads K :=
    pair_mem_prod.mpr ⟨b,pair_mem_prod.mpr ⟨q,pair_mem_prod.mpr ⟨v,j⟩⟩⟩
  obtain ⟨w,d,_⟩ := c.2 _ b'
  exact (t _ b' w d y).symm.trans (r _ w ((e a b p q u v i j x z w).mp d) y).symm

def FourTransfer (U N K : ZFSet.{u}) :=
  UniversalFour U K ∧ ∃ D, OldTables U N (quads K) K D ∧
    ∀ A, FourLabelsIn U U K A → FourLabelsIn U N K (ApplyTable (quads K) K A D)

theorem FourTransfer.host (h : FourTransfer U N K) : ∃ A, FourLabelsIn U N K A := by
  obtain ⟨b,D,_,lift⟩ := h
  obtain ⟨A,a⟩ := four_interface.mp b
  exact ⟨_,lift A a⟩

theorem FourTransfer.universal (h : FourTransfer U N K) (inc : U ⊆ N) :
    UniversalFour N K := by
  obtain ⟨_,a⟩ := h.host
  exact a.weaken inc

end IU1634.Internal
