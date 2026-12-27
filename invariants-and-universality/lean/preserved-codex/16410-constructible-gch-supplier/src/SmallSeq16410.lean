import ThinSeq16410

/-! Constructible assignments and their recognition in the unaugmented
membership language. All tests apply before any choice principle in L. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Test
variable {M : ZFCModel.{0}} {A B s t x : M.obj}

def smallSeq (M : ZFCModel.{0}) (A : M.obj) := sep M (seq M A) (InL M)

theorem smallSeq_iff (M : ZFCModel.{0}) (A s : M.obj) :
    M.mem s (smallSeq M A) ↔ M.Map s M.omega A ∧ InL M s := by
  rw [smallSeq,sep_iff (inL_df (DF.input M)),seq_iff]

namespace Small
theorem set_by_test (h : ∀ x, M.mem x B → InL M x) {P : (Nat → Obj M) → Prop}
    (t : Test M P) (v : Nat → Obj M) (d : ∀ x : Obj M, M.mem x.val B ↔ P (push x v)) :
    InL M B := by
  obtain ⟨p,e⟩ := t
  refine class_set h p (fun i => (v i).val) (fun i => (v i).2) ?_
  intro x hx
  let a : Obj M := ⟨x,hx⟩
  have q : (fun i => (push a v i).val) = push x (fun i => (v i).val) := by
    funext i;cases i <;> rfl
  exact (d a).trans ((e _).symm.trans ((obj_truth p (push a v)).trans (by rw [q])))

theorem empty_test (M : ZFCModel.{0}) (n : Nat) :
    Test M (fun v => v n=emptyL M) := by
  have t : Test M (fun v => ∀ x, ¬mem M x (v n)) := by inner16410
  exact t.congr fun _ => ⟨fun h => obj_ext _ _ fun x =>
    iff_of_false (h x) (M.laws.empty_spec _),fun e => e.symm ▸ fun _ => M.laws.empty_spec _⟩

theorem succ_test (M : ZFCModel.{0}) (i j : Nat) :
    Test M (fun v => v j=sucL M (v i)) := by
  have t : Test M (fun v => ∀ x, mem M x (v j) ↔ mem M x (v i) ∨ x=v i) := by inner16410
  have step (x y : Obj M) : mem M x (sucL M y) ↔ mem M x y ∨ x=y :=
    (M.mem_succ y.val x.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)
  exact t.congr fun _ => ⟨fun h => obj_ext _ _ (fun x => (h x).trans (step x _).symm),
    fun e x => by rw [e,step]⟩

def Closed (M : ZFCModel.{0}) (Y : Obj M) :=
  mem M (emptyL M) Y ∧ ∀ x, mem M x Y → mem M (sucL M x) Y

theorem closed_test (M : ZFCModel.{0}) (i : Nat) :
    Test M (fun v => Closed M (v i)) := by
  have t : Test M (fun v => (∃ e, e=emptyL M ∧ mem M e (v i)) ∧
      ∀ x, mem M x (v i) → ∃ y, y=sucL M x ∧ mem M y (v i)) := by
    apply Test.both
    · apply Test.some;apply Test.both; apply empty_test; apply Test.atom
    apply Test.every; apply Test.imp; apply Test.atom; apply Test.some
    apply Test.both;apply succ_test;apply Test.atom
  exact t.congr fun _ => by simp [Closed]

theorem omega_test (M : ZFCModel.{0}) (i : Nat) :
    Test M (fun v => (v i).val=M.omega) := by
  have t : Test M (fun v => Closed M (v i) ∧ ∀ b, Closed M b →
      ∀ x, mem M x (v i) → mem M x b) := by
    apply Test.both;apply closed_test; apply Test.every;apply Test.imp;apply closed_test
    inner16410
  obtain ⟨h,g⟩ := obj_infinity M
  refine t.congr fun v => ?_
  constructor
  · intro k
    exact congrArg Subtype.val (obj_ext (v i) (omegaL M) fun x =>
      ⟨k.2 _ h x,g _ k.1 x⟩)
  intro e
  have eq : v i=omegaL M := Subtype.ext e
  rw [eq];exact ⟨h,g⟩

theorem map_test (M : ZFCModel.{0}) (k i j : Nat) :
    Test M (fun s => M.Map (s k).val (s i).val (s j).val) := by
  have t : Test M (fun s =>
    (∀ z, mem M z (s k) → ∃ x y, mem M x (s i) ∧ mem M y (s j) ∧ z=ordPair M x y) ∧
    (∀ x, mem M x (s i) → ∃ y, mem M y (s j) ∧ hit M (s k) x y ∧
      ∀ z, hit M (s k) x z → z=y)) := by inner16410
  apply t.congr
  intro s
  constructor
  · rintro ⟨p,q⟩
    have rel : M.Rel (s i).val (s j).val (s k).val (M.atPair (s k).val) := by
      refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
      intro z m
      obtain ⟨x,y,a,b,e⟩ := p ⟨z,inL_down (s k).2 m⟩ m
      exact ⟨_,_,a,b,congrArg Subtype.val e⟩
    refine (rel.map ?_).1
    intro x u
    obtain ⟨y,b,a,e⟩ := q ⟨x,inL_down (s i).2 u⟩ u
    exact ⟨y.val,b,a,fun z n v => congrArg Subtype.val (e ⟨z,inL_down (s j).2 n⟩ v)⟩
  intro m
  constructor
  · intro z a
    obtain ⟨x,b,e⟩ := m.1 z.val a
    exact ⟨⟨x,inL_down (s i).2 b⟩,⟨_,inL_down (s j).2 (m.2 x b).1⟩,
      b,(m.2 x b).1,Subtype.ext e⟩
  intro x a
  exact ⟨⟨_,inL_down (s j).2 (m.2 x.val a).1⟩,(m.2 _ a).1,(m.2 _ a).2,
    fun _ c => Subtype.ext (map_at m c).symm⟩
end Small

theorem small_inL (h : InL M A) : InL M (smallSeq M A) := by
  refine Small.set_by_test (fun _ m => ((smallSeq_iff _ _ _).mp m).2)
    (Small.map_test M 0 1 2) (push (omegaL M) (fun _ => ⟨A,h⟩)) ?_
  exact fun x => (smallSeq_iff M A x.val).trans (and_iff_left x.2)

theorem test_small (M : ZFCModel.{0}) (i j w : Nat) :
    Test M (fun s => (s w).val=M.omega ∧ (s j).val=smallSeq M (s i).val) := by
  have t : Test M (fun s => (s w).val=M.omega ∧
      ∀ x : Obj M, mem M x (s j) ↔ M.Map x.val (s w).val (s i).val) := by
    apply Test.both; apply Small.omega_test
    apply Test.every;apply Test.iff;apply Test.atom;apply Small.map_test
  apply t.congr
  intro s;apply and_congr_right;intro e
  rw [e]
  constructor
  · intro g
    apply M.laws.ext
    intro x;rw [smallSeq_iff]
    exact ⟨fun h => ⟨(g ⟨x,inL_down (s j).2 h⟩).mp h,inL_down (s j).2 h⟩,
      fun p => (g ⟨x,p.2⟩).mpr p.1⟩
  intro a x
  rw [mem,a,smallSeq_iff,and_iff_left x.2]

namespace Small

theorem entries (a : InL M A) (m : M.Map s M.omega A) (z : M.obj) (h : M.mem z s) :
    InL M z := by
  obtain ⟨n,k,rfl⟩ := m.1 z h
  exact (ordPair M ⟨n,inL_down (omegaL M).2 k⟩ ⟨_,inL_down a (m.2 n k).1⟩).2

theorem constant (a : InL M A) (k : M.mem x A) :
    ∃ s, M.mem s (smallSeq M A) ∧ M.ev s M.empty = x := by
  obtain ⟨s,m,c⟩ := M.func M.omega A (fun _ => x) (DF.const _ _) (fun _ _ => k)
  refine ⟨s,(smallSeq_iff _ _ _).mpr ⟨m,?_⟩,c _ M.laws.infinity.1.1⟩
  have t : Test M (fun v => ∃ n, mem M n (v 1) ∧ v 0=ordPair M n (v 2)) := by inner16410
  refine set_by_test (entries a m) t (push (omegaL M) (fun _ => ⟨x,inL_down a k⟩)) ?_
  intro z
  change M.mem z.val s ↔ ∃ n, mem M n (omegaL M) ∧ z=ordPair M n ⟨x,inL_down a k⟩
  have e (n) (u : M.mem n M.omega) : M.app s n=x := (ev_map m u).symm.trans (c _ u)
  constructor
  · intro w
    obtain ⟨i,r,v⟩ := m.1 z.val w
    rw [e i r] at v
    exact ⟨⟨i,inL_down (omegaL M).2 r⟩,r,Subtype.ext v⟩
  rintro ⟨n,u,rfl⟩
  change M.atPair s n.val x
  rw [← e _ u]
  exact (m.2 _ u).2

theorem prepend (a : InL M A) (k : M.mem x A) (w : M.mem s (smallSeq M A)) :
    ∃ t, M.mem t (smallSeq M A) ∧ shift M s t ∧ M.ev t M.empty = x := by
  obtain ⟨m,g⟩ := (smallSeq_iff _ _ _).mp w
  obtain ⟨t,v,e,l⟩ := extend_seq ((seq_iff _ _ _).mpr m) k
  have u := (seq_iff _ _ _).mp v
  refine ⟨t,(smallSeq_iff _ _ _).mpr ⟨u,?_⟩,l,e⟩
  have p : Test M (fun d => d 0=ordPair M (d 1) (d 2) ∨
      ∃ n y j, hit M (d 3) n y ∧ j=sucL M n ∧ d 0=ordPair M j y) := by
    apply Test.either;apply Test.ordered;apply Test.some;apply Test.some;apply Test.some
    apply Test.both;apply Test.atp;apply Test.both;apply succ_test;apply Test.ordered
  let X : Obj M := ⟨x,inL_down a k⟩
  let f : Obj M := ⟨s,g⟩
  refine set_by_test (entries a u) p (push (emptyL M) (push X (fun _ => f))) ?_
  intro z
  change M.mem z.val t ↔ z=ordPair M (emptyL M) X ∨
      ∃ n y j, hit M f n y ∧ j=sucL M n ∧ z=ordPair M j y
  have zero := (ev_map u M.laws.infinity.1.1).symm.trans e
  have step (n) (b : M.mem n M.omega) : M.app t (M.succ n)=M.app s n :=
    (ev_map u (M.laws.infinity.1.2 n b)).symm.trans ((l n b).trans (ev_map m b))
  constructor
  · intro c
    obtain ⟨i,r,b⟩ := u.1 z.val c
    rcases M.pred i r with rfl|⟨n,hn,rfl⟩
    · rw [zero] at b
      exact .inl (Subtype.ext b)
    rw [step n hn] at b
    exact .inr ⟨⟨n,inL_down (omegaL M).2 hn⟩,⟨_,inL_down a (m.2 n hn).1⟩,
      _,(m.2 n hn).2,rfl,Subtype.ext b⟩
  rintro (rfl|⟨n,y,_,b,rfl,rfl⟩)
  · change M.atPair t M.empty x
    rw [←zero]
    exact (u.2 _ M.laws.infinity.1.1).2
  change M.atPair s n.val y.val at b
  have i := (pair_domain m b).1
  change M.atPair t (M.succ n.val) y.val
  rw [←map_at m b,←step n.val i]
  exact (u.2 _ (M.laws.infinity.1.2 _ i)).2

end Small

theorem small_adequate (h : InL M A) : Adequate M A (smallSeq M A) :=
  ⟨fun _ m => (seq_iff M _ _).mpr ((smallSeq_iff _ _ _).mp m).1,
    fun _ k => Small.constant h k,fun _ w _ k => Small.prepend h k w⟩

end IU16410.Construct
