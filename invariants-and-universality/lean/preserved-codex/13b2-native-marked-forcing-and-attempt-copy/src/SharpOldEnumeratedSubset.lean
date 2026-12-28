import SharpOldFiniteSubset
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- No new subsets of a genuinely internally finite set in this original
forcing extension. An old surjective enumeration supplies the finite
support; no claim is made about externally finite sets. -/
theorem sharp_old_enumerated_subset (M : Presentation O) (g : Generic O G)
    {n D f : V.obj} (hn : V.mem n V.omega)
    (fm : V.Map f n D)
    (surj : ∀ y, V.mem y D → ∃ x, V.mem x n ∧ V.atPair f x y)
    {A : (extension M g).obj} (hA : (extension M g).sub A (check M g D)) :
    ∃ B, V.sub B D ∧ check M g B = A := by
  let E := extension M g
  let j := check M g
  obtain ⟨C,c⟩ := E.cut (j n) (push (j f) (E.env A))
    (fun s => ∃ y, E.atPair (s 1) (s 0) y ∧ E.mem y (s 2)) (by int16410)
  change ∀ x, E.mem x C ↔ E.mem x (j n) ∧ ∃ y, E.atPair (j f) x y ∧ E.mem y A at c
  obtain ⟨B,b,bc⟩ := sharp_old_finite_subset M g hn (fun x hx => ((c x).mp hx).1)
  obtain ⟨R,r⟩ := V.cut D (push B (V.env f))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
  change ∀ y, V.mem y R ↔ V.mem y D ∧ ∃ x, V.mem x B ∧ V.atPair f x y at r
  have rf : E.Map (j f) (j n) (j D) := (sharp_original_map_iff M g _ _ _).mp fm
  have equiv (y : V.obj) (hy : V.mem y D) : V.mem y R ↔ E.mem (j y) A := by
    constructor
    · intro h
      obtain ⟨_,x,hx,edge⟩ := (r y).mp h
      have hC : E.mem (j x) C := bc ▸ (sharp_ground_membership M g _ _).mpr hx
      obtain ⟨_,v,ev,hv⟩ := (c _).mp hC
      have ey : E.atPair (j f) (j x) (j y) := (old_edge M g _ _ _).mpr edge
      exact ((map_at rf ev).symm.trans (map_at rf ey)) ▸ hv
    · intro hyA
      obtain ⟨x,hx,ex⟩ := surj y hy
      have hC : E.mem (j x) C := (c _).mpr
        ⟨(sharp_ground_membership M g _ _).mpr hx,_,(old_edge M g _ _ _).mpr ex,hyA⟩
      exact (r y).mpr ⟨hy,x,(sharp_ground_membership M g _ _).mp (bc.symm ▸ hC),ex⟩
  refine ⟨R,fun y hy => ((r y).mp hy).1,?_⟩
  apply E.laws.ext
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp hy
    exact (equiv x ((r x).mp hx).1).mp hx
  · intro hy
    obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp (hA y hy)
    exact (sharp_ground_membership M g _ _).mpr ((equiv x hx).mpr hy)

end IU13B2.Dyadic.InternalTree.Loom
