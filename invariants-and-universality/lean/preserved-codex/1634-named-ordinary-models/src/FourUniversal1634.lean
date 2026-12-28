import FaceAgreement1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {K S F C : ZFSet.{u}}

/- A single internal function on all quadruples. A guest can be
any graph belonging to this model. Each label has precisely the
three specified inputs, ordered by the corresponding deletion. -/
def UniversalFour (M K : ZFSet.{u}) :=
  ∃ D ∈ M, IsFunc (quads K) K D ∧
    ∀ H ∈ M, IsFunc (quads K) K H →
    ∃ L : Fin 4 → ZFSet.{u}, quad (L 0) (L 1) (L 2) (L 3) ∈ M ∧
      (∀ i, L i ∈ M ∧ IsFunc (triples K) K (L i)) ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K, ∀ s ∈ K, ∀ x : Fin 4 → ZFSet.{u},
        (∀ i, pair (omitArg i p q r s) (x i) ∈ L i) →
        ∀ y, pair (quad p q r s) y ∈ H ↔ pair (quad (x 0) (x 1) (x 2) (x 3)) y ∈ D

include U in
theorem universal_from_addresses (hw : omega ∈ M) (ord : OrdinalSet K) (k : ∅ ∈ K)
    (d : Tags M (triples K) S K F C) {A : Fin 4 → ZFSet.{u}} (ad : Addresses M K A)
    (typed : ∀ i e n, pair e n ∈ A i → n ∈ omega) : UniversalFour M K := by
  let E := quads K
  let P := faceGraph K
  let T := relation E K (Proposal M E F C P A)
  let D := DefaultLeast E K T
  have b := d.codomain
  have em : E ∈ M := U.prod b d.domain
  have pm (i) := (four_coordinates U b i).1
  have tm : T ∈ M := proposal_in U em b d.first d.second pm ad.mem
  have fn := least_func E T ord k
  refine ⟨D,least_in U em b k tm,fn,fun H hm g => ?_⟩
  let L := fun i => Labels M (triples K) K S F C (P i) (A i) H
  have lm (i) : L i ∈ M := d.labels_in U hw (pm i) (ad.mem i) hm
  have funL (i) : IsFunc (triples K) K (L i) :=
    d.label_func U hw k (pm i) (ad.mem i) hm g (ad.unique i)
  refine ⟨L,U.pairing (lm 0) (U.pairing (lm 1) (U.pairing (lm 2) (lm 3))),
    fun i => ⟨lm i,funL i⟩,?_⟩
  intro p hp q hq r hr s hs x t y
  let e := quad p q r s
  let face := fun i => omitArg i p q r s
  have pe (i) : pair e (face i) ∈ P i := face_entry i hp hq hr hs
  have u : e ∈ E := pair_mem_prod.mpr ⟨hp,pair_mem_prod.mpr ⟨hq,pair_mem_prod.mpr ⟨hr,hs⟩⟩⟩
  have cx (i) := (pair_mem_prod.mp ((funL i).1 (t i))).2
  have mx (i) := U.down b (cx i)
  let z := quad (x 0) (x 1) (x 2) (x 3)
  have zc : z ∈ E := pair_mem_prod.mpr ⟨cx 0,pair_mem_prod.mpr
    ⟨cx 1,pair_mem_prod.mpr ⟨cx 2,cx 3⟩⟩⟩
  obtain ⟨v,m,_⟩ := g.2 _ u
  have vc := (pair_mem_prod.mp (g.1 m)).2
  have side (i) := label_side U d em g (pe i) (typed i) (t i) m
  have positive : pair z v ∈ T :=
    rel_mem.mpr ⟨zc,vc,e,u,_,mx 0,_,mx 1,_,mx 2,_,mx 3,rfl,side 0,side 1,side 2,side 3⟩
  have hit : pair z v ∈ D := by
    refine rel_mem.mpr ⟨zc,vc,.inl ⟨positive,?_⟩⟩
    rintro ⟨v',j,p'⟩
    have eq := four_agree U hw em d ad g m face x pe t (rel_mem.mp p').2.2
    exact mem_irrefl _ (eq ▸ j)
  exact ⟨fun n => (func_single g m n) ▸ hit,fun n => (func_single fn hit n) ▸ m⟩

end IU1634.Internal
