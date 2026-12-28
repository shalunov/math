import IU13BCertUpward

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


open Candidate

theorem Up.all {R : Env M → M.obj → Prop}
    (h : Up M (fun s => R (fun i => s (i+1)) (s 0)))
    (small : ∀ T, M.isTrans T → ∀ s, Inside M T s → ∀ x, ¬ R s x → M.mem x T) :
    Up M (fun s => ∀ x, R s x) := by
  obtain ⟨φ,d,u⟩ := h
  refine ⟨.all φ,fun s => forall_congr' fun x => d (push x s),?_⟩
  intro T t s m b x
  apply Classical.byContradiction
  intro n
  have i := small _ t _ m x n
  exact n (u _ t _ (extend m i) (b x i))

theorem Up.all₂ {R : Env M → M.obj → M.obj → Prop}
    (h : Up M (fun s => R (fun i => s (i+2)) (s 1) (s 0)))
    (small : ∀ T, M.isTrans T → ∀ s, Inside M T s → ∀ x y, ¬ R s x y → M.mem x T ∧ M.mem y T) :
    Up M (fun s => ∀ x y, R s x y) := by
  obtain ⟨φ,d,u⟩ := h
  refine ⟨.all (.all φ),fun s => forall_congr' fun x => forall_congr' fun y =>
    d (push y (push x s)),?_⟩
  intro T t s m b x y
  apply Classical.byContradiction
  intro n
  obtain ⟨i,j⟩ := small _ t _ m x y n
  exact n (u _ t _ (extend (extend m i) j) (b x i y j))

theorem Up.all₃ {R : Env M → M.obj → M.obj → M.obj → Prop}
    (h : Up M (fun s => R (fun i => s (i+3)) (s 2) (s 1) (s 0)))
    (small : ∀ T, M.isTrans T → ∀ s, Inside M T s → ∀ x y z,
      ¬ R s x y z → M.mem x T ∧ M.mem y T ∧ M.mem z T) :
    Up M (fun s => ∀ x y z, R s x y z) := by
  obtain ⟨φ,d,u⟩ := h
  refine ⟨.all (.all (.all φ)),fun s => forall_congr' fun x => forall_congr' fun y =>
    forall_congr' fun z => d (push z (push y (push x s))),?_⟩
  intro T t s m b x y z
  apply Classical.byContradiction
  intro n
  obtain ⟨i,j,k⟩ := small _ t _ m x y z n
  exact n (u _ t _ (extend (extend (extend m i) j) k) (b x i y j z k))

theorem pair_inside (t : M.isTrans T) (h : M.mem (M.pair x y) T) :
    M.mem x T ∧ M.mem y T :=
  ⟨t _ h _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    t _ h _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem ordered_inside (t : M.isTrans T) (h : M.mem (M.ordered x y) T) :
    M.mem x T ∧ M.mem y T :=
  pair_inside t (pair_inside t h).2

theorem entry_inside (t : M.isTrans T) (h : M.mem A T) (l : M.atPair A x y) :
    M.mem x T ∧ M.mem y T :=
  ordered_inside t (t _ h _ l)

theorem row_inside (t : M.isTrans T) (h : M.mem A T) (l : Row M A p x y) :
    M.mem p T ∧ M.mem x T ∧ M.mem y T :=
  ⟨(entry_inside t h l).1,ordered_inside t (entry_inside t h l).2⟩

theorem read_inside (t : M.isTrans T) (h : M.mem a T) (l : IU11121.Extension.Reads M E p x a) :
    M.mem x T := by
  obtain ⟨_,_,m⟩ := l
  exact (entry_inside t h m).1

end IU13B.ModelBT.Wadge.Projective.Short.Certificate
