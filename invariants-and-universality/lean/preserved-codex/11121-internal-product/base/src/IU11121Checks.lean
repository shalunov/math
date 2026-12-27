import IU11121Collection

/-! Ground check names for the complete order, without choosing a top.
A certificate can provide several names for an object. Their images
will agree by bisimulation. No external recursion on membership. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}

def Labels (V : ZFCModel.{0}) (C T : V.obj) :=
  ∀ x u, V.atPair T x u →
    (∀ y, V.mem y x → ∃ v, V.atPair T y v ∧ ∀ p, V.mem p C → V.atPair u v p) ∧
    (∀ v p, V.atPair u v p → ∃ y, V.mem y x ∧ V.atPair T y v)

def Checked (V : ZFCModel.{0}) (C x u : V.obj) :=
  ∃ T, Labels V C T ∧ V.atPair T x u

theorem dLabels (V : ZFCModel.{0}) (C T : ℕ) :
    V.D (fun s => Labels V (s C) (s T)) := by
  unfold Labels
  int16410

theorem dChecked (V : ZFCModel.{0}) (C x u : ℕ) :
    V.D (fun s => Checked V (s C) (s x) (s u)) := by
  unfold Checked
  apply D.some
  exact (dLabels V (C+1) 0).both (D.atPair V 0 (x+1) (u+1))

theorem second_bound {T x u : V.obj} (h : V.atPair T x u) :
    V.mem u (V.sUnion (V.sUnion T)) := by
  exact (V.laws.union_spec _ _).mpr ⟨V.pair x u,(V.laws.union_spec _ _).mpr
    ⟨V.ordered x u,h,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

/-- One internal graph of labels covers a ground family. -/
theorem family {C x : V.obj} (h : ∀ y, V.mem y x → ∃ v, Checked V C y v) :
    ∃ T, Labels V C T ∧ ∀ y, V.mem y x → ∃ v, V.atPair T y v := by
  let rel : GroundRelation V := fun e y T => Labels V (e 0) T ∧ ∃ v, V.atPair T y v
  have d : InternallyCodedRelation V rel := by
    intro ι i j
    unfold rel
    apply D.both (dLabels V (ι 0) j)
    int16410
  obtain ⟨W,hW⟩ := ground_internal_witness_bound (ground_transitive_cover V) d (V.env C) x
  obtain ⟨B,hB⟩ := V.cut W (V.env C) _ (dLabels V 1 0)
  let T := V.sUnion B
  have up {A y v : V.obj} (a : V.mem A B) (m : V.atPair A y v) : V.atPair T y v :=
    (V.laws.union_spec _ _).mpr ⟨A,a,m⟩
  refine ⟨T,?_,?_⟩
  · intro y v m
    obtain ⟨U,u,k⟩ := (V.laws.union_spec _ _).mp m
    have l : Labels V C U := ((hB U).mp u).2
    have step := l y v k
    constructor
    · intro z zy
      obtain ⟨t,b,f⟩ := step.1 _ zy
      exact ⟨t,up u b,f⟩
    · intro w p e
      obtain ⟨z,zy,b⟩ := step.2 w p e
      exact ⟨z,zy,up u b⟩
  · intro y hy
    obtain ⟨v,U,l,m⟩ := h y hy
    obtain ⟨A,b,hA,w,wa⟩ := hW y hy ⟨U,l,v,m⟩
    exact ⟨w,up ((hB A).mpr ⟨b,hA⟩) wa⟩

theorem label_parent {C x : V.obj} (h : ∀ y, V.mem y x → ∃ v, Checked V C y v) :
    ∃ u, Checked V C x u := by
  obtain ⟨T,t,allY⟩ := family h
  have d : V.D (fun s => ∃ y, V.mem y (s 1) ∧ V.atPair (s 2) y (s 0)) := by int16410
  obtain ⟨B,hB⟩ := V.cut (V.sUnion (V.sUnion T)) (push x (V.env T)) _ d
  obtain ⟨u,hu⟩ := V.cartesian B C
  let F := V.adjoin T (V.ordered x u)
  have up {a b : V.obj} (m : V.atPair T a b) : V.atPair F a b :=
    (V.adjoin_iff _ _ _).mpr (.inl m)
  refine ⟨u,F,?_,(V.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro a b m
  rcases (V.adjoin_iff _ _ _).mp m with old|eq
  · have step := t a b old
    constructor
    · intro y yx
      obtain ⟨v,yv,e⟩ := step.1 _ yx
      exact ⟨v,up yv,e⟩
    · intro v p e
      obtain ⟨y,yx,yv⟩ := step.2 v p e
      exact ⟨y,yx,up yv⟩
  · obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    constructor
    · intro y ya
      obtain ⟨v,yv⟩ := allY y ya
      have vb := (hB v).mpr ⟨second_bound yv,y,ya,yv⟩
      exact ⟨v,up yv,fun p pc => (product_entry hu _ _).mpr ⟨vb,pc⟩⟩
    · intro v p e
      obtain ⟨y,ya,yv⟩ := ((hB _).mp ((product_entry hu v p).mp e).1).2
      exact ⟨y,ya,up yv⟩

theorem labels_total (V : ZFCModel.{0}) (C x : V.obj) : ∃ u, Checked V C x u := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V x
  have d : V.D (fun s => ¬ ∃ u, Checked V (s 1) (s 0) u) := by
    apply D.neg
    apply D.some
    exact dChecked V 2 1 0
  obtain ⟨B,hB⟩ := V.cut H (V.env C) _ d
  by_contra fail
  have bad := (hB x).mpr ⟨m,fail⟩
  obtain ⟨a,b,low⟩ := V.laws.foundation B (fun e => V.laws.empty_spec x (e ▸ bad))
  obtain ⟨aH,no⟩ := (hB a).mp b
  apply no
  apply label_parent
  intro y ya
  exact Classical.byContradiction fun z => low y ya ((hB _).mpr ⟨t a aH _ ya,z⟩)

theorem from_label {C x u : V.obj} (c : Checked V C x u) {v p : V.obj} (h : V.atPair u v p) :
    ∃ y, V.mem y x ∧ Checked V C y v := by
  obtain ⟨T,l,t⟩ := c
  obtain ⟨y,m,b⟩ := (l x u t).2 v p h
  exact ⟨y,m,T,l,b⟩

theorem to_label {C x u : V.obj} (c : Checked V C x u) {y : V.obj} (h : V.mem y x) :
    ∃ v, Checked V C y v ∧ ∀ p, V.mem p C → V.atPair u v p := by
  obtain ⟨T,l,t⟩ := c
  obtain ⟨v,b,f⟩ := (l x u t).1 y h
  exact ⟨v,⟨T,l,b⟩,f⟩

end IU11121.Extension
