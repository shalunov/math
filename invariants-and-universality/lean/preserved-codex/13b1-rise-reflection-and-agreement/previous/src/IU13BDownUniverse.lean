import IU13BDownRun

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

open IU16410.CohenRealization IU13B1.Large

theorem tower (M : ZFCModel.{0}) (φ : Formula) (A : M.obj) :
    ∃ H B, M.Map H M.omega B ∧ M.atPair H M.empty A ∧
      ∀ i, M.mem i M.omega → Advance M φ (M.app H i) (M.app H (M.succ i)) := by
  let env := push M.omega (push M.empty (M.env A))
  obtain ⟨ψ,c⟩ := dReach M φ 2 3 4 1 0
  have e (i x) : ψ.holds M.mem (push x (push i env)) ↔ Reach M φ M.omega M.empty A i x := c _
  obtain ⟨B,r⟩ := M.laws.replacement ψ env M.omega (fun i hi => by
    obtain ⟨x,h⟩ := reaches M φ A i hi
    exact ⟨x,(e _ _).mpr h,fun y l => Reach.unique ((e _ _).mp l) h hi⟩)
  obtain ⟨R,d⟩ := M.relate M.omega B env
    (fun s => Reach M φ (s 2) (s 3) (s 4) (s 0) (s 1)) (by apply dReach)
  change M.Rel M.omega B R (Reach M φ M.omega M.empty A) at d
  obtain ⟨H,m,g⟩ := select d (fun i hi => by
    obtain ⟨X,x⟩ := reaches M φ A i hi
    exact ⟨X,(r _).mpr ⟨i,hi,(e _ _).mpr x⟩,x⟩)
  have z := M.laws.infinity.1.1
  refine ⟨H,B,m,(g _ z).unique (initial M φ A) z ▸ (m.2 _ z).2,?_⟩
  intro i hi
  obtain ⟨Y,l⟩ := advance M φ (M.app H i)
  have hn := M.laws.infinity.1.2 _ hi
  rw [(g _ hn).unique ((g _ hi).step hi l) hn]
  exact l

theorem global_bounds (φ : Formula) (h : ∀ i, M.mem i M.omega →
    Bounds M φ (M.app H i) (M.app H (M.succ i)))
    (t : UnionOf M H T) : Bounds M φ T T := by
  induction φ with
  | eq _ _ => trivial
  | mem _ _ => trivial
  | bot => trivial
  | imp _ _ a b => exact ⟨a (fun _ hi => (h _ hi).1),b (fun _ hi => (h _ hi).2)⟩
  | all φ ih =>
    refine ⟨ih (fun _ hi => (h _ hi).1),?_⟩
    intro p hp q
    obtain ⟨i,hi,l⟩ := (t _).mp hp
    obtain ⟨y,v,z⟩ := (h _ hi).2 p l q
    exact ⟨y,(t _).mpr ⟨_,M.laws.infinity.1.2 _ hi,v⟩,z⟩

theorem universe_set (M : ZFCModel.{0}) (φ : Formula) (A : M.obj) :
    ∃ T, M.sub A T ∧ M.isTrans T ∧ Paired M T ∧ Bounds M φ T T := by
  obtain ⟨H,B,m,r,h⟩ := tower M φ A
  obtain ⟨T,k⟩ := M.cut (M.sUnion B) (M.env H)
    (fun s => ∃ i X, M.atPair (s 1) i X ∧ M.mem (s 0) X) (by int16410)
  change ∀ z, M.mem z T ↔ M.mem z (M.sUnion B) ∧ ∃ i X, M.atPair H i X ∧ M.mem z X at k
  have union : UnionOf M H T := by
    intro z
    refine (k _).trans ⟨?_,?_⟩
    · rintro ⟨_,i,X,b,u⟩
      exact ⟨i,(pair_domain m b).1,by rwa [map_at m b]⟩
    rintro ⟨i,hi,v⟩
    exact ⟨(M.laws.union_spec _ _).mpr ⟨_,(m.2 _ hi).1,v⟩,i,_,(m.2 _ hi).2,v⟩
  have inside (i) (hi : M.mem i M.omega) : M.sub (M.app H i) T :=
    fun _ w => (union _).mpr ⟨i,hi,w⟩
  have step (i) (hi : M.mem i M.omega) := (h _ hi).spec.2.1
  refine ⟨T,map_at m r ▸ inside _ M.laws.infinity.1.1,?_,?_,
    global_bounds φ (fun _ hi => (h _ hi).spec.2.2.2) union⟩
  · intro x hx y hy
    obtain ⟨i,hi,l⟩ := (union _).mp hx
    exact inside _ (M.laws.infinity.1.2 _ hi) _ ((h _ hi).spec.1 _ (step _ hi _ l) _ hy)
  intro x y hx hy
  obtain ⟨i,hi,u⟩ := (union _).mp hx
  obtain ⟨j,hj,v⟩ := (union _).mp hy
  have next (n) (hn : M.mem n M.omega) (a : M.mem x (M.app H n)) (b : M.mem y (M.app H n)) :
      M.mem (M.ordered x y) T := by
    obtain ⟨_,rfl,g⟩ := (h n hn).spec.2.2.1 x y a b
    exact inside _ (M.laws.infinity.1.2 _ hn) _ g
  have nest := IU13B1.Prepare.nested m step
  rcases M.omega_ord.2.2 _ _ hi hj with rfl|l|l
  · exact next i hi u v
  · exact next j hj (nest _ hj _ l _ u) v
  exact next i hi u (nest _ hi _ l _ v)

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
