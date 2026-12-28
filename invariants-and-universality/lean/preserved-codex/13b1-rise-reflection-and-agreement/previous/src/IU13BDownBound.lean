import IU13BDownWorld

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

open IU16410.CohenRealization IU13B1.Large

theorem together (M : ZFCModel.{0}) (A B : M.obj) : ∃ S, M.sub A S ∧ M.sub B S :=
  ⟨M.sUnion (M.pair A B),fun _ v =>
    (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),v⟩,fun _ v =>
    (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),v⟩⟩

theorem bounds (M : ZFCModel.{0}) (φ : Formula) (A : M.obj) : ∃ B, Bounds M φ A B := by
  induction φ with
  | eq _ _ => exact ⟨A,trivial⟩
  | mem _ _ => exact ⟨A,trivial⟩
  | bot => exact ⟨A,trivial⟩
  | imp φ ψ a b =>
    obtain ⟨X,l⟩ := a
    obtain ⟨Y,r⟩ := b
    obtain ⟨B,x,y⟩ := together M X Y
    exact ⟨B,enlarge φ (fun _ u => u) x l,enlarge ψ (fun _ u => u) y r⟩
  | all φ h =>
    obtain ⟨X,l⟩ := h
    have d : InternallyCodedRelation M (fun _ => Miss M φ) := fun _ i j => dMiss M φ i j
    obtain ⟨Y,r⟩ := ground_internal_witness_bound (ground_transitive_cover M) d (M.env A) A
    obtain ⟨B,x,y⟩ := together M X Y
    refine ⟨B,enlarge φ (fun _ u => u) x l,?_⟩
    intro p hp w
    obtain ⟨z,m,t⟩ := r _ hp w
    exact ⟨z,y _ m,t⟩

theorem stage_trans (h : RankStage M a T) : M.isTrans T := by
  intro x hx y hy
  obtain ⟨D,R,i,f,X,s,_,d,c,t⟩ := (h _).mp hx
  obtain ⟨j,hj,u⟩ := c.2.1 y (c.2.2.1 _ (pair_domain c.1 t).2 _ hy)
  exact (h _).mpr ⟨D,R,j,f,X,s,hj,d,c,u⟩

def Covers (M : ZFCModel.{0}) (φ : Formula) (A B : M.obj) :=
  M.sub A B ∧ (∀ x y, M.mem x A → M.mem y A → ∃ z, z = M.ordered x y ∧ M.mem z B) ∧
    Bounds M φ A B

def Eligible (M : ZFCModel.{0}) (φ : Formula) (A a : M.obj) :=
  M.Ordinal a ∧ ∃ B, RankStage M a B ∧ Covers M φ A B

theorem dEligible (M : ZFCModel.{0}) (φ : Formula) (A a : Nat) :
    M.D (fun s => Eligible M φ (s A) (s a)) := by
  unfold Eligible Covers
  apply D.both (dRankOrdinal M a)
  apply D.some
  apply D.both (dRankStage M (a+1) 0)
  apply D.both (D.sub M (A+1) 0)
  apply D.both _ (dBounds M φ (A+1) 0)
  int16410

theorem eligible (M : ZFCModel.{0}) (φ : Formula) (A : M.obj) : ∃ a, Eligible M φ A a := by
  obtain ⟨B,t⟩ := bounds M φ A
  obtain ⟨P,j⟩ := M.cartesian A A
  obtain ⟨X,h,k⟩ := together M A P
  obtain ⟨Y,l,u⟩ := together M X B
  obtain ⟨a,q,r⟩ := stage_member_some_ordinal (ground_transitive_cover M) Y
  obtain ⟨T,v,_⟩ := rank_stage_exists M a
  have m := stage_trans v Y ((v _).mpr r)
  refine ⟨a,q,T,v,fun _ w => m _ (l _ (h _ w)),?_,
    enlarge φ (fun _ w => w) (fun _ w => m _ (u _ w)) t⟩
  exact fun x y hx hy => ⟨_,rfl,m _ (l _ (k _ ((j _).mpr ⟨x,y,hx,hy,rfl⟩)))⟩

def Advance (M : ZFCModel.{0}) (φ : Formula) (A B : M.obj) :=
  ∃ a, Eligible M φ A a ∧ (∀ b, M.mem b a → ¬Eligible M φ A b) ∧ RankStage M a B

theorem dAdvance (M : ZFCModel.{0}) (φ : Formula) (A B : Nat) :
    M.D (fun s => Advance M φ (s A) (s B)) := by
  unfold Advance
  apply D.some
  apply D.both (dEligible M φ (A+1) 0)
  apply D.both _ (dRankStage M 0 (B+1))
  apply D.every
  exact (D.atom M 0 1).imp (dEligible M φ (A+2) 0).neg

theorem advance (M : ZFCModel.{0}) (φ : Formula) (A : M.obj) : ∃ B, Advance M φ A B := by
  obtain ⟨a,u⟩ := eligible M φ A
  obtain ⟨D,d⟩ := M.cut (M.succ a) (M.env A) _ (dEligible M φ 1 0)
  change ∀ b, M.mem b D ↔ M.mem b (M.succ a) ∧ Eligible M φ A b at d
  obtain ⟨b,h,min⟩ := M.laws.foundation D (nonempty_set ((d _).mpr ⟨at_top M a,u⟩))
  obtain ⟨v,e⟩ := (d _).mp h
  obtain ⟨B,t,_⟩ := rank_stage_exists M b
  exact ⟨B,b,e,fun c hc l => min _ hc ((d _).mpr ⟨(next_ordinal u.1).1 _ v _ hc,l⟩),t⟩

theorem Advance.unique {φ : Formula} (h : Advance M φ A B) (k : Advance M φ A C) : B = C := by
  obtain ⟨a,e,l,g⟩ := h
  obtain ⟨b,s,m,w⟩ := k
  rcases ord_cases e.1 s.1 with rfl|u|u
  · exact M.laws.ext _ _ fun z => (g z).trans (w z).symm
  · exact (m _ u e).elim
  exact (l _ u s).elim

theorem Advance.spec {φ : Formula} (h : Advance M φ A B) : M.isTrans B ∧ Covers M φ A B := by
  obtain ⟨a,⟨_,X,t,u⟩,_,l⟩ := h
  obtain rfl := M.laws.ext _ _ fun z => (t z).trans (l z).symm
  exact ⟨stage_trans l,u⟩

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
