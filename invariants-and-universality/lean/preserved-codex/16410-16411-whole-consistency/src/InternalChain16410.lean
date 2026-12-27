import BranchProjection16410

/-! Hausdorff's maximal chain principle in the original membership model.
The selected family is a separated set. Both least counterexamples are
taken in the model's well-order, without any external induction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000
namespace IU16410.DouchaMixed
open ZFCModel
variable {M : ZFCModel.{0}} {S O v R x y z X Y : M.obj}

def Before (M : ZFCModel.{0}) (v x y : M.obj) : Prop :=
  ∃ i j, M.atPair v x i ∧ M.atPair v y j ∧ M.mem i j

def Comparable (M : ZFCModel.{0}) (R y x : M.obj) : Prop :=
  M.atPair R y x ∨ M.atPair R x y

def Fits (M : ZFCModel.{0}) (S v R X x : M.obj) : Prop :=
  ∀ y, M.mem y S → Before M v y x → M.mem y X → Comparable M R y x

def InitialRule (M : ZFCModel.{0}) (S v R X x : M.obj) : Prop :=
  ∀ y, M.mem y S → Before M v y x → (M.mem y X ↔ Fits M S v R X y)

theorem dInitialRule (M : ZFCModel.{0}) (S v R X x : Nat) :
    M.D (fun e => InitialRule M (e S) (e v) (e R) (e X) (e x)) := by
  unfold InitialRule Fits Before Comparable
  sets16410

theorem dFits (M : ZFCModel.{0}) (S v R X x : Nat) :
    M.D (fun e => Fits M (e S) (e v) (e R) (e X) (e x)) := by
  unfold Fits Before Comparable
  sets16410

theorem before_iff (V : M.Map v S O) (hx : M.mem x S) (hy : M.mem y S) :
    Before M v x y ↔ M.mem (M.app v x) (M.app v y) := by
  refine ⟨?_,fun h => ⟨_,_,(V.2 _ hx).2,(V.2 _ hy).2,h⟩⟩
  rintro ⟨_,_,a,b,c⟩
  rw [map_at V a,map_at V b]
  exact c

theorem first_index (V : M.Map v S O) (sub : M.sub X S) (ne : X ≠ M.empty) :
    ∃ x, M.mem x X ∧ ∀ y, M.mem y S → Before M v y x → ¬M.mem y X := by
  obtain ⟨D,r⟩ := M.cut O (push X (M.env v))
    (fun s => ∃ y, M.mem y (s 1) ∧ M.atPair (s 2) y (s 0)) (by sets16410)
  change ∀ i, M.mem i D ↔ M.mem i O ∧ ∃ y, M.mem y X ∧ M.atPair v y i at r
  have val (y) (hy : M.mem y X) : M.mem (M.app v y) D :=
    (r _).mpr ⟨(V.2 _ (sub _ hy)).1,y,hy,(V.2 _ (sub _ hy)).2⟩
  obtain ⟨x,hx,_⟩ := M.laws.foundation _ ne
  obtain ⟨_,k,s⟩ := M.laws.foundation _ (nonempty_set (val x hx))
  obtain ⟨_,a,ha,z⟩ := (r _).mp k
  refine ⟨a,ha,?_⟩
  intro y hy b e
  have p := (before_iff V hy (sub _ ha)).mp b
  rw [map_at V z] at p
  exact s _ p (val y e)

theorem rule_unique (V : M.Map v S O) (ord : M.Ordinal O)
    (A : InitialRule M S v R X x) (B : InitialRule M S v R Y x) (hx : M.mem x S) :
    Fits M S v R X x ↔ Fits M S v R Y x := by
  obtain ⟨D,r⟩ := M.cut S (push v (push x (push X (M.env Y))))
    (fun s => Before M (s 1) (s 0) (s 2) ∧ ¬(M.mem (s 0) (s 3) ↔ M.mem (s 0) (s 4)))
    (by unfold Before; sets16410)
  change ∀ z, M.mem z D ↔ M.mem z S ∧ Before M v z x ∧ ¬(M.mem z X ↔ M.mem z Y) at r
  have all (z) (hz : M.mem z S) (zx : Before M v z x) : M.mem z X ↔ M.mem z Y := by
    apply Classical.byContradiction
    intro diff
    obtain ⟨a,ha,least⟩ := first_index V (fun _ h => ((r _).mp h).1)
      (nonempty_set ((r z).mpr ⟨hz,zx,diff⟩))
    obtain ⟨as',ax,no⟩ := (r a).mp ha
    have agree (y) (hy : M.mem y S) (ya : Before M v y a) : M.mem y X ↔ M.mem y Y := by
      have yx := (before_iff V hy hx).mpr (ord.2.1 _ (V.2 _ hx).1 _
        ((before_iff V as' hx).mp ax) _ ((before_iff V hy as').mp ya))
      exact Classical.byContradiction (fun n => least y hy ya ((r y).mpr ⟨hy,yx,n⟩))
    apply no
    rw [A _ as' ax,B _ as' ax]
    exact ⟨fun h y hy p b => h y hy p ((agree y hy p).mpr b),
      fun h y hy p b => h y hy p ((agree y hy p).mp b)⟩
  exact ⟨fun h y hy p b => h y hy p ((all y hy p).mpr b),
    fun h y hy p b => h y hy p ((all y hy p).mp b)⟩

theorem internal_maximal_chain (M : ZFCModel.{0}) (S R : M.obj) :
    ∃ C, M.sub C S ∧ (∀ a b, M.mem a C → M.mem b C → a = b ∨ Comparable M R a b) ∧
      ∀ a, M.mem a S → (∀ b, M.mem b C → Comparable M R b a) → M.mem a C := by
  obtain ⟨O,ord,v,V,inj,_⟩ := M.laws.choice S
  obtain ⟨C,r⟩ := M.cut S (push S (push v (M.env R)))
    (fun s => ∃ Y, InitialRule M (s 1) (s 2) (s 3) Y (s 0) ∧ Fits M (s 1) (s 2) (s 3) Y (s 0))
    (by repeat first | apply dInitialRule | apply dFits | apply D.some | apply D.both)
  change ∀ x, M.mem x C ↔ M.mem x S ∧ ∃ Y, InitialRule M S v R Y x ∧ Fits M S v R Y x at r
  obtain ⟨D,d⟩ := M.cut S (push S (push v (push R (M.env C))))
    (fun s => ¬(M.mem (s 0) (s 4) ↔ Fits M (s 1) (s 2) (s 3) (s 4) (s 0)))
    (by repeat first | apply dFits | apply D.atom | apply D.iff | apply D.neg)
  change ∀ x, M.mem x D ↔ M.mem x S ∧ ¬(M.mem x C ↔ Fits M S v R C x) at d
  have rule (x) (hx : M.mem x S) : M.mem x C ↔ Fits M S v R C x := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,ha,min⟩ := first_index V (fun _ h => ((d _).mp h).1) (nonempty_set ((d _).mpr ⟨hx,bad⟩))
    obtain ⟨as',no⟩ := (d _).mp ha
    have h : InitialRule M S v R C a := fun y hy lt =>
      Classical.byContradiction (fun n => min _ hy lt ((d _).mpr ⟨hy,n⟩))
    apply no
    refine ⟨?_,fun e => (r _).mpr ⟨as',C,h,e⟩⟩
    intro ac
    obtain ⟨_,Y,i,f⟩ := (r _).mp ac
    exact (rule_unique V ord i h as').mp f
  have sub : M.sub C S := fun a h => ((r a).mp h).1
  refine ⟨C,sub,?_,fun a ha c => (rule _ ha).mpr (fun b _ _ m => c _ m)⟩
  intro a b ha hb
  have s := sub _ ha
  have t := sub _ hb
  rcases ord.2.2 _ _ (V.2 _ s).1 (V.2 _ t).1 with eq|lt|gt
  · exact .inl (inj _ _ s t eq)
  · exact .inr ((rule _ t).mp hb _ s ((before_iff V s t).mpr lt) ha)
  exact .inr (Or.symm ((rule _ s).mp ha _ t ((before_iff V t s).mpr gt) hb))
end IU16410.DouchaMixed
