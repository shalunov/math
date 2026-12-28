import SharpOldFiniteProducts
import SharpCodeDecode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- Recover actual tagged reads of the new parser on an arbitrary old
internally finite grid. Both child links and atom-operand links are
recorded, with their original numerical labels. -/
theorem sharp_old_scoped_tags (M : Presentation O) (g : Generic O G)
    {t n m : V.obj} (ht : V.mem t V.omega) (hn : V.mem n V.omega)
    (hm : V.mem m V.omega) (e : (extension M g).obj) :
    ∃ B : V.obj, ∀ tag i j,
      V.mem tag t → V.mem i n → V.mem j m →
      (V.mem (V.ordered tag (V.ordered i j)) B ↔
        sharpTagAt (extension M g) e (check M g tag) (check M g i) (check M g j)) := by
  let E := extension M g
  let k := check M g
  obtain ⟨P,p⟩ := V.cartesian n m
  obtain ⟨Q,q⟩ := V.cartesian t P
  obtain ⟨A,a⟩ := E.cut (k Q) (E.env e)
    (fun s => ∃ tag i j z, z = E.ordered i j ∧ s 0 = E.ordered tag z ∧
      sharpTagAt E (s 1) tag i j) (by unfold sharpTagAt; int16410)
  change ∀ x, E.mem x A ↔ E.mem x (k Q) ∧ ∃ tag i j z,
    z = E.ordered i j ∧ x = E.ordered tag z ∧ sharpTagAt E e tag i j at a
  obtain ⟨B,_,b⟩ := sharp_old_tagged_grid M g ht hn hm p q (fun x hx => ((a x).mp hx).1)
  have pair (i j : V.obj) : k (V.ordered i j) = E.ordered (k i) (k j) := by
    simp only [k,E,Sets.ordered,Sets.singleton,sharp_ground_pair M g]
    rfl
  refine ⟨B,fun tag i j htag hi hj => ?_⟩
  have bound : V.mem (V.ordered tag (V.ordered i j)) Q :=
    (q _).mpr ⟨tag,_,htag,(p _).mpr ⟨i,j,hi,hj,rfl⟩,rfl⟩
  refine ((sharp_ground_membership M g _ _).symm).trans ?_
  change E.mem (k (V.ordered tag (V.ordered i j))) (k B) ↔
    sharpTagAt E e (k tag) (k i) (k j)
  have b' : k B = A := b
  rw [b']
  refine (a (k (V.ordered tag (V.ordered i j)))).trans ?_
  have bound' : E.mem (k (V.ordered tag (V.ordered i j))) (k Q) :=
    (sharp_ground_membership M g _ _).mpr bound
  have eq' : k (V.ordered tag (V.ordered i j)) =
      E.ordered (k tag) (E.ordered (k i) (k j)) :=
    (pair tag (V.ordered i j)).trans (congrArg (E.ordered (k tag)) (pair i j))
  constructor
  · rintro ⟨_,tag',i',j',z,rfl,eq,y⟩
    obtain ⟨rfl,s⟩ := ordered_inj (M := E) (eq'.symm.trans eq)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) s
    exact y
  · intro y
    exact ⟨bound',_,_,_,_,rfl,eq',y⟩

end IU13B2.Dyadic.InternalTree.Loom
