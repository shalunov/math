import GreedyUnion16410
import SmallSeq16410
/-! Compile finitely many binary rules into one table of labelled triples. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A B r s D x y z : Obj M}

structure Rule (M : ZFCModel.{0}) where
  call : Obj M → Obj M → Obj M → Prop
  uniq : ∀ x y z w, call x y z → call x y w → z=w
  test : ∀ i j k : Nat, Test M (fun s => call (s i) (s j) (s k))

def Coded (M : ZFCModel.{0}) : List (Rule M) → Obj M → Obj M → Obj M → Obj M → Prop
  | [],_,_,_,_ => False
  | t::ts,i,x,y,z => (i=emptyL M ∧ t.call x y z) ∨
      ∃ j, mem M j (omegaL M) ∧ i=sucL M j ∧ Coded M ts j x y z

theorem code_test (M : ZFCModel.{0}) (ts : List (Rule M)) (i x y z : Nat) :
    Test M (fun s => Coded M ts (s i) (s x) (s y) (s z)) := by
  have nat (j : Nat) : Test M (fun s => mem M (s j) (omegaL M)) := by
    have w : Test M (fun s => ∃ a : Obj M, a.val=M.omega ∧ mem M (s j) a) := by
      apply Test.some; apply Test.both; apply Small.omega_test; apply Test.atom
    exact w.congr fun _ => ⟨fun ⟨a,h,m⟩ => (show a=omegaL M from Subtype.ext h) ▸ m,
      fun h => ⟨omegaL M,rfl,h⟩⟩
  induction ts generalizing i x y z with
  | nil => exact ⟨.bot,fun _ => Iff.rfl⟩
  | cons t ts ih =>
    simp only [Coded]
    apply Test.either
    · exact (Small.empty_test _ _).both (t.test _ _ _)
    apply Test.some; apply Test.both; apply nat
    apply Test.both;apply Small.succ_test;apply ih

theorem code_uniq {ts : List (Rule M)} {i w : Obj M}
    (p : Coded M ts i x y z) (q : Coded M ts i x y w) : z=w := by
  induction ts generalizing i with
  | nil => exact False.elim p
  | cons t ts ih =>
    simp only [Coded] at p q
    rcases p with ⟨e,h⟩|⟨j,m,e,h⟩ <;> rcases q with ⟨b,k⟩|⟨l,n,b,k⟩
    · exact t.uniq _ _ _ _ h k
    · exact (M.succ_ne l.val (congrArg Subtype.val (b.symm.trans e))).elim
    · exact (M.succ_ne j.val (congrArg Subtype.val (e.symm.trans b))).elim
    have eq : j=l := Subtype.ext (M.succ_inj m n (congrArg Subtype.val (e.symm.trans b)))
    subst l; exact ih h k

theorem code_exists {ts : List (Rule M)} {t : Rule M} (m : t ∈ ts) (h : t.call x y z) :
    ∃ i, mem M i (omegaL M) ∧ Coded M ts i x y z := by
  induction ts with
  | nil => simp at m
  | cons a ts ih =>
    rcases List.mem_cons.mp m with rfl|u
    · exact ⟨_,(obj_infinity M).1.1,.inl ⟨rfl,h⟩⟩
    obtain ⟨i,w,e⟩ := ih u
    exact ⟨_,(obj_infinity M).1.2 _ w,.inr ⟨_,w,rfl,e⟩⟩

def Entry (M : ZFCModel.{0}) (ts : List (Rule M)) (U p : Obj M) :=
  ∃ i x y z a b, mem M i U ∧ mem M x U ∧ mem M y U ∧ mem M z U ∧
    Coded M ts i x y z ∧ a=ordPair M x y ∧ b=ordPair M i a ∧ p=ordPair M b z

theorem table (U : Obj M) (ts : List (Rule M)) :
    ∃ T, Functional M T ∧ ∀ i x y z, mem M i U → mem M x U → mem M y U → mem M z U →
      Coded M ts i x y z → Derive M T i x y z := by
  have d : Test M (fun s => Entry M ts (s 1) (s 0)) := by
    unfold Entry
    repeat first | apply code_test | apply Test.atom | apply Test.ordered | apply Test.both | apply Test.some
  let K (x : Obj M) := powerL M (powerL M x)
  let J (x y : Obj M) := unionL M (pairL M x y)
  have left {a b x : Obj M} (m : mem M x a) : mem M x (J a b) :=
    (join_iff M a.val b.val x.val).mpr (.inl m)
  have right {a b x : Obj M} (m : mem M x b) : mem M x (J a b) :=
    (join_iff M a.val b.val x.val).mpr (.inr m)
  obtain ⟨p,e⟩ := d
  obtain ⟨T,b⟩ := obj_separation p (fun _ => U) (K (J U (K (J U (K U)))))
  have spec (l) : mem M l T ↔ Entry M ts U l := by
    have t : p.holds (mem M) (push l (fun _ => U)) ↔ Entry M ts U l := e _
    rw [b,t]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,x,y,z,a,u,n,j,k,m,_,rfl,rfl,rfl⟩ := h
    exact pair_bound (right (pair_bound (left n) (right (pair_bound j k)))) (left m)
  have dec {i x y z} (h : Derive M T i x y z) : Coded M ts i x y z := by
    obtain ⟨u,v,w,a,c,l,_,_,_,_,q,rfl,rfl,t⟩ := (spec _).mp h
    obtain ⟨j,rfl⟩ := hit_unique t
    obtain ⟨rfl,k⟩ := hit_unique j
    obtain ⟨rfl,rfl⟩ := hit_unique k
    exact q
  exact ⟨T,fun _ _ _ _ _ v w => code_uniq (dec v) (dec w),
    fun i x y z n j k m q => (spec _).mpr ⟨i,x,y,z,_,_,n,j,k,m,q,rfl,rfl,rfl⟩⟩

end IU16410.Construct.GreedyOrder
