import SharpOldEnumeratedSubset
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- Subsets of an actual tagged bounded parser grid are old: take genuine
old rows, then recover the internally finite sequence of these rows. -/
theorem sharp_old_rows_product (M : Presentation O) (g : Generic O G)
    {n D P : V.obj} (hn : V.mem n V.omega) (prod : V.Product n D P)
    (oldRows : ∀ A : (extension M g).obj, (extension M g).sub A (check M g D) →
      ∃ B, V.sub B D ∧ check M g B = A)
    {A : (extension M g).obj} (hA : (extension M g).sub A (check M g P)) :
    ∃ B, V.sub B P ∧ check M g B = A := by
  let E := extension M g
  let j := check M g
  let row (i Y : E.obj) := ∀ y, E.mem y Y ↔ E.mem y (j D) ∧ E.atPair A i y
  obtain ⟨f,fr⟩ := E.relate (j n) (j (V.power D)) (push (j D) (E.env A))
    (fun s => ∀ y, E.mem y (s 1) ↔ E.mem y (s 2) ∧ E.atPair (s 3) (s 0) y)
    (by int16410)
  change E.Rel (j n) (j (V.power D)) f row at fr
  obtain ⟨mf,read⟩ := fr.map (fun i _ => by
    obtain ⟨Y,k⟩ := E.cut (j D) (push A (E.env i))
      (fun s => E.atPair (s 1) (s 2) (s 0)) (by int16410)
    change row i Y at k
    obtain ⟨Z,hZ,e⟩ := oldRows Y (fun y h => ((k y).mp h).1)
    exact ⟨Y,e ▸ (sharp_ground_membership M g _ _).mpr ((V.laws.power_spec _ _).mpr hZ),
      k,fun Z' _ r => E.laws.ext _ _ fun y => (r y).trans (k y).symm⟩)
  obtain ⟨Q,pq⟩ := V.cartesian V.omega (V.power D)
  obtain ⟨F,_,fe⟩ := sharp_old_finite_assignment M g pq
    ((sharp_ground_membership M g _ _).mpr hn) mf
  obtain ⟨B,b⟩ := V.cut P (V.env F)
    (fun s => ∃ i y Y, s 0 = V.ordered i y ∧ V.atPair (s 1) i Y ∧ V.mem y Y)
    (by int16410)
  change ∀ p, V.mem p B ↔ V.mem p P ∧
    (∃ i y Y, p = V.ordered i y ∧ V.atPair F i Y ∧ V.mem y Y) at b
  have pair (i y : V.obj) : j (V.ordered i y) = E.ordered (j i) (j y) := by
    simp only [j,E,Sets.ordered,Sets.singleton,sharp_ground_pair M g]
    rfl
  have ex (i y : V.obj) (hi : V.mem i n) (hy : V.mem y D) :
      V.mem (V.ordered i y) B ↔ E.mem (j (V.ordered i y)) A := by
    have hi' := (sharp_ground_membership M g _ _).mpr hi
    have hy' := (sharp_ground_membership M g _ _).mpr hy
    rw [pair,b]
    constructor
    · rintro ⟨_,i',y',Y,eq,e,h⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      have edge : E.atPair f (j i) (j Y) := fe ▸ (old_edge M g _ _ _).mpr e
      have val := (map_at mf edge).symm ▸ read _ hi'
      exact ((val _).mp ((sharp_ground_membership M g _ _).mpr h)).2
    · intro h
      have old := (mf.2 _ hi').1
      obtain ⟨Y,_,ey⟩ := ((extension_spec M g).1 _ _).mp old
      change j Y = E.app f (j i) at ey
      have edge : E.atPair f (j i) (j Y) := by rw [ey]; exact (mf.2 _ hi').2
      have val : row (j i) (j Y) := by rw [ey]; exact read _ hi'
      exact ⟨(prod _).mpr ⟨i,y,hi,hy,rfl⟩,i,y,Y,rfl,
        (old_edge M g _ _ _).mp (fe.symm ▸ edge),
        (sharp_ground_membership M g _ _).mp ((val _).mpr ⟨hy',h⟩)⟩
  refine ⟨B,fun x hx => ((b x).mp hx).1,?_⟩
  apply E.laws.ext
  intro x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := ((extension_spec M g).1 _ _).mp hx
    obtain ⟨i,y,hi,hy,rfl⟩ := (prod _).mp ((b _).mp hz).1
    exact (ex i y hi hy).mp hz
  · intro hx
    obtain ⟨z,hz,rfl⟩ := ((extension_spec M g).1 _ _).mp (hA _ hx)
    obtain ⟨i,y,hi,hy,rfl⟩ := (prod _).mp hz
    exact (sharp_ground_membership M g _ _).mpr ((ex i y hi hy).mpr hx)

/-- All three labels/coordinate levels can have a nonstandard internally
finite bound; the actual rooted parser subgraph thus can be recovered old. -/
theorem sharp_old_tagged_grid (M : Presentation O) (g : Generic O G)
    {t n m P Q : V.obj} (ht : V.mem t V.omega) (hn : V.mem n V.omega)
    (hm : V.mem m V.omega) (p : V.Product n m P) (q : V.Product t P Q)
    {A : (extension M g).obj} (hA : (extension M g).sub A (check M g Q)) :
    ∃ B, V.sub B Q ∧ check M g B = A :=
  sharp_old_rows_product M g ht q
    (fun _ h => sharp_old_rows_product M g hn p
      (fun _ h' => sharp_old_finite_subset M g hm h') h) hA

end IU13B2.Dyadic.InternalTree.Loom
