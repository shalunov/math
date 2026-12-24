import IUPrintedComparableDecoratedRolesStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 4900000
variable {b : Ordinal.{u}} {Z : Type v} {A : Type w}
variable (K : DecorationData b Z A)

theorem decorationLeafEq_flip {x y : Z} {r : Rank b} {p q : DecorationLeaf r}
    (h : decorationLeafEq K x y r p q) : decorationLeafEq K y x r q p := by
  have e : (p.raw r).1=(q.raw r).1 := by
    cases p <;> cases q <;> have H := h.1 <;> simp [DecorationLeaf.layout,DecorationLeaf.raw] at H ⊢
    exact congrArg Subtype.val H
  exact ⟨h.1.symm,e ▸ letterEq_flip _ _ _ _ _ h.2⟩

theorem decorationLeafEq_trans {x y z : Z} {r : Rank b} {p q t : DecorationLeaf r}
    (h : decorationLeafEq K x y r p q) (k : decorationLeafEq K y z r q t) :
    decorationLeafEq K x z r p t := by
  have e : (p.raw r).1=(q.raw r).1 := by
    cases p <;> cases q <;> have H := h.1 <;> simp [DecorationLeaf.layout,DecorationLeaf.raw] at H ⊢
    exact congrArg Subtype.val H
  exact ⟨h.1.trans k.1,letterEq_trans _ _ _ _ _ _ _ h.2 (e.symm ▸ k.2)⟩

theorem decorationListEq_flip {x y : Z} {r : Rank b} {l m : List (DecorationLeaf r)}
    (h : List.Forall₂ (decorationLeafEq K x y r) l m) :
    List.Forall₂ (decorationLeafEq K y x r) m l :=
  (h.imp fun _ _ h=>decorationLeafEq_flip K h).flip

theorem decorationListEq_trans {x y z : Z} {r : Rank b} {l m t : List (DecorationLeaf r)}
    (h : List.Forall₂ (decorationLeafEq K x y r) l m)
    (k : List.Forall₂ (decorationLeafEq K y z r) m t) :
    List.Forall₂ (decorationLeafEq K x z r) l t :=
  lists_rel_trans (E:=decorationLeafEq K x y r) (F:=decorationLeafEq K y z r)
    (G:=decorationLeafEq K x z r) (fun _ _ _=>decorationLeafEq_trans K) h k

def StableDecoration (x : Z) (r : Rank b) : Prop :=
  ∀ a l m,List.Forall₂ (decorationLeafEq K x x r) l m→
    K.sign x a (l.map (DecorationLeaf.raw r))=K.sign x a (m.map (DecorationLeaf.raw r))

theorem matchingDecorationTuple (x y : Z) (r : Rank b)
    (h : ∀ q : Rank b,q.1≤r.1→PlacementRosterLe (K.underlying x) (K.underlying y) q)
    (l : List (DecorationLeaf r)) :
    ∃ m,List.Forall₂ (decorationLeafEq K x y r) l m := by
  induction l with
  | nil=>exact ⟨[],List.Forall₂.nil⟩
  | cons p l ih =>
    obtain ⟨m,hm⟩ := ih
    cases p with
    | inl p =>
      obtain ⟨j,hj⟩ := h p.1.1 p.1.2.le p.2
      exact ⟨Sum.inl (p.1,j)::m,List.Forall₂.cons ⟨rfl,hj⟩ hm⟩
    | inr i =>
      obtain ⟨j,hj⟩ := h r le_rfl i
      exact ⟨Sum.inr j::m,List.Forall₂.cons ⟨rfl,hj⟩ hm⟩

variable [Countable (Rank b)] [Countable A] [Nonempty A]

theorem decoratedRosterLe_forces_base (x y : Z) (r : Rank b)
    (h : PlacementRosterLe (decoratedRaw K x) (decoratedRaw K y) r) :
    PlacementRosterLe (K.underlying x) (K.underlying y) r := by
  intro i
  obtain ⟨j,hj⟩ := h (plainSlot i)
  have he := (decoratedLetterEq_roles K x y r (plainSlot i) j).mp hj
  rw [decorationRole_plain] at he
  generalize k : @decorationRole b A _ _ _ r j = D at he
  cases D with
  | inl j => exact ⟨j,he⟩
  | inr d => exact False.elim he

theorem decoratedRosterLe_of_base_and_sign (x y : Z) (r : Rank b)
    (hB : ∀ q : Rank b,q.1≤r.1→PlacementRosterLe (K.underlying x) (K.underlying y) q)
    (hS : ∀ a l m,List.Forall₂ (decorationLeafEq K x y r) l m→
      K.sign x a (l.map (DecorationLeaf.raw r))=K.sign y a (m.map (DecorationLeaf.raw r))) :
    PlacementRosterLe (decoratedRaw K x) (decoratedRaw K y) r := by
  intro i
  generalize e : @decorationRole b A _ _ _ r i = v
  cases v with
  | inl n =>
    obtain ⟨j,hj⟩ := hB r le_rfl n
    refine ⟨plainSlot j,(decoratedLetterEq_roles K x y r i _).mpr ?_⟩
    rw [e,decorationRole_plain]
    exact hj
  | inr v =>
    obtain ⟨a,l⟩ := v
    obtain ⟨m,hM⟩ := matchingDecorationTuple K x y r hB l
    obtain ⟨j,hj⟩ := decorationRole_flag r (a,m)
    refine ⟨j,(decoratedLetterEq_roles K x y r i j).mpr ?_⟩
    rw [e,hj]
    exact ⟨rfl,hS a l m hM,hM⟩

theorem decoratedRosterLe_detects_sign (x y : Z) (r : Rank b) (hStable : StableDecoration K y r)
    (hR : PlacementRosterLe (decoratedRaw K x) (decoratedRaw K y) r)
    (a : A) (l m : List (DecorationLeaf r)) (hM : List.Forall₂ (decorationLeafEq K x y r) l m) :
    K.sign x a (l.map (DecorationLeaf.raw r))=K.sign y a (m.map (DecorationLeaf.raw r)) := by
  obtain ⟨i,hi⟩ := decorationRole_flag r (a,l)
  obtain ⟨j,hj⟩ := hR i
  have he := (decoratedLetterEq_roles K x y r i j).mp hj
  rw [hi] at he
  generalize e : @decorationRole b A _ _ _ r j = v at he
  cases v with
  | inl j => exact False.elim he
  | inr q =>
    obtain ⟨a',m'⟩ := q
    obtain ⟨rfl,hS,hM'⟩ := he
    exact hS.trans (hStable a m' m (decorationListEq_trans K (decorationListEq_flip K hM') hM))

theorem decoratedSign_makes_incomparable (x y : Z) (r : Rank b)
    (stableX : StableDecoration K x r) (stableY : StableDecoration K y r)
    (a : A) (l m : List (DecorationLeaf r)) (hM : List.Forall₂ (decorationLeafEq K x y r) l m)
    (h : K.sign x a (l.map (DecorationLeaf.raw r))≠K.sign y a (m.map (DecorationLeaf.raw r))) :
    ¬PlacementRosterLe (decoratedRaw K x) (decoratedRaw K y) r ∧
      ¬PlacementRosterLe (decoratedRaw K y) (decoratedRaw K x) r :=
  ⟨fun hR=>h (decoratedRosterLe_detects_sign K x y r stableY hR a l m hM),
    fun hR=>h (decoratedRosterLe_detects_sign K y x r stableX hR a m l
      (decorationListEq_flip K hM)).symm⟩

theorem decoratedLe_symmetry_over_common_base (x y : Z) (r : Rank b)
    (stableY : StableDecoration K y r)
    (hBase : ∀ q : Rank b,q.1≤r.1→PlacementRosterLe (K.underlying y) (K.underlying x) q)
    (h : PlacementRosterLe (decoratedRaw K x) (decoratedRaw K y) r) :
    PlacementRosterLe (decoratedRaw K y) (decoratedRaw K x) r :=
  decoratedRosterLe_of_base_and_sign K y x r hBase (fun a l m hM=>
    (decoratedRosterLe_detects_sign K x y r stableY h a m l (decorationListEq_flip K hM)).symm)

theorem decorated_incomparable_first (x y : Z) (t : Rank b)
    (stableX : ∀ q,StableDecoration K x q) (stableY : ∀ q,StableDecoration K y q)
    (hOld : ∀ q : Rank b,q.1<t.1→PlacementRosterLe (K.underlying x) (K.underlying y) q ∧
      PlacementRosterLe (K.underlying y) (K.underlying x) q)
    (hT : ¬PlacementRosterLe (decoratedRaw K x) (decoratedRaw K y) t ∧
      ¬PlacementRosterLe (decoratedRaw K y) (decoratedRaw K x) t)
    (q : Rank b) (hQ : PlacementFirstDifference (decoratedRaw K x) (decoratedRaw K y) q) :
    ¬PlacementRosterLe (decoratedRaw K x) (decoratedRaw K y) q ∧
      ¬PlacementRosterLe (decoratedRaw K y) (decoratedRaw K x) q := by
  have le : q.1≤t.1 := not_lt.mp (fun ht=>hT.1 (hQ.1 t ht).1)
  rcases le.eq_or_lt with e|lt
  · exact (Subtype.ext e : q=t).symm ▸ hT
  · exact ⟨fun h=>hQ.2 ⟨h,decoratedLe_symmetry_over_common_base K x y q (stableY q)
      (fun s hs=>(hOld s (hs.trans_lt lt)).2) h⟩,
    fun h=>hQ.2 ⟨decoratedLe_symmetry_over_common_base K y x q (stableX q)
      (fun s hs=>(hOld s (hs.trans_lt lt)).1) h,h⟩⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.decoratedSign_makes_incomparable
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.decoratedLe_symmetry_over_common_base
