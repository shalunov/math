import IU13BTailActual

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

def Below (M : ZFCModel.{0}) (E p X : M.obj) :=
  ∀ q, M.atPair E q p → ∃ r, M.atPair E r q ∧ M.mem r X

def Demand (M : ZFCModel.{0}) (E D p : M.obj) (J : M.obj → Prop) :=
  ∃ X, M.mem X D ∧ Below M E p X ∧ ∀ r, M.mem r X → J r

structure Local (M : ZFCModel.{0}) (C E D : M.obj) (G : Set M.obj) : Prop where
  order : Ordered M C E
  valid : ∀ p ∈ G, M.mem p C
  up : ∀ p ∈ G, ∀ q, M.atPair E p q → q ∈ G
  dir : ∀ p ∈ G, ∀ q ∈ G, ∃ u ∈ G, M.atPair E u p ∧ M.atPair E u q
  meets : ∀ X, M.mem X D → ∀ p ∈ G, Below M E p X → ∃ r ∈ G, M.mem r X

variable {G : Set M.obj}

theorem Local.hit (h : Local M C E D G) {J : M.obj → Prop} (i : p ∈ G)
    (d : Demand M E D p J) : ∃ r ∈ G, J r := by
  obtain ⟨X,m,b,k⟩ := d
  obtain ⟨r,z,v⟩ := h.meets X m p i b
  exact ⟨r,z,k _ v⟩

theorem Local.read (h : Local M C E D G) (i : p ∈ G) (d : IU11121.Extension.Reads M E p x a) :
    ∃ q ∈ G, M.atPair a x q := by
  obtain ⟨_,l,k⟩ := d
  exact ⟨_,h.up _ i _ l,k⟩

theorem demand (o : Ordered M C E) {J : M.obj → Prop}
    (l : ∃ f, ∃ s, ∀ r, J r ↔ Formula.holds M.mem (push r s) f)
    (d : ∀ q, M.atPair E q p → ∃ r, M.atPair E r q ∧ J r) :
    Demand M E (M.power C) p J := by
  obtain ⟨f,s,k⟩ := l
  obtain ⟨X,v⟩ := M.cut C s _ (show M.D (fun y => f.holds M.mem y) from ⟨f,fun _ => Iff.rfl⟩)
  refine ⟨X,(M.laws.power_spec _ _).mpr (fun _ h => ((v _).mp h).1),?_,
    fun _ h => (k _).mpr ((v _).mp h).2⟩
  intro q h
  obtain ⟨r,b,z⟩ := d q h
  exact ⟨r,b,(v _).mpr ⟨(o.2.1 _ _ b).1,(k _).mp z⟩⟩

end IU13B1.Sparse
