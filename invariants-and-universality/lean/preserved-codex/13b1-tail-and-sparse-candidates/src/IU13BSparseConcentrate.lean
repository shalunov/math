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

open IU13B1.Large IU13B.ModelBT.Wadge IU16410.ZFCModel.Bank13B2
variable {κ δ μ V I L J Z g : M.obj}

theorem rows (u : Ultra M κ μ) (s : Small M κ I) (R : M.obj) :
    ∃ X, M.mem X μ ∧ ConstantRows M I R X := by
  obtain ⟨d,dk,a,m,h⟩ := s
  obtain ⟨B,b⟩ := M.relate d κ (push I (push a (M.env R)))
    (fun e => ∃ i, M.mem i (e 2) ∧ M.atPair (e 3) i (e 0) ∧ M.atPair (e 4) i (e 1))
    (by int16410)
  change M.Rel d κ B (fun j x => ∃ i, M.mem i I ∧ M.atPair a i j ∧ M.atPair R i x) at b
  obtain ⟨X,x,r⟩ := u.homogeneous _ dk B
  refine ⟨X,x,?_⟩
  intro i hi y z hy hz
  have e (w) (hw : M.mem w X) : M.atPair B (M.app a i) w ↔ M.atPair R i w := by
    rw [b.2 _ _ (m.2 i hi).1 (u.sets _ x _ hw)]
    constructor
    · rintro ⟨i',h',e',r'⟩
      obtain rfl := h i' i h' hi (map_at m e')
      exact r'
    exact fun t => ⟨i,hi,(m.2 _ hi).2,t⟩
  exact (e _ hy).symm.trans ((r _ (m.2 _ hi).1 _ _ hy hz).trans (e _ hz))

theorem sets (u : Ultra M κ μ) (s : Small M κ I) (m : M.Map f κ T)
    (t : ∀ i, M.mem i κ → M.sub (M.app f i) I) :
    ∃ X, M.mem X μ ∧ ∀ i j, M.mem i X → M.mem j X → M.app f i = M.app f j := by
  obtain ⟨R,r⟩ := M.relate I κ (M.env f)
    (fun s => ∃ a, M.atPair (s 2) (s 1) a ∧ M.mem (s 0) a) (by int16410)
  change M.Rel I κ R (fun x i => ∃ a, M.atPair f i a ∧ M.mem x a) at r
  obtain ⟨X,x,h⟩ := rows u s R
  refine ⟨X,x,?_⟩
  intro i j hi hj
  have e (y) (hy : M.mem y I) (a) (ha : M.mem a X) : M.atPair R y a ↔ M.mem y (M.app f a) := by
    have l := u.sets _ x _ ha
    rw [r.2 _ _ hy l]
    constructor
    · rintro ⟨b,p,w⟩
      rwa [map_at m p]
    exact fun z => ⟨_,(m.2 a l).2,z⟩
  apply M.laws.ext
  intro y
  by_cases hy : M.mem y I
  · exact (e y hy _ hi).symm.trans ((h _ hy _ _ hi hj).trans (e _ hy _ hj))
  exact ⟨fun z => (hy (t i (u.sets _ x _ hi) _ z)).elim,
    fun z => (hy (t j (u.sets _ x _ hj) _ z)).elim⟩

end IU13B1.Sparse
