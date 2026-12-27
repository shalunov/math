import OrderBaseInner16410

/-! Collapse of a well-order to its ordinal in the literal inner class.
All graphs, image sets and induction tests are formed on the constructible
subtype using separation and replacement, prior to proving choice there. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Test
variable {M : ZFCModel.{0}}

namespace IWOrder
variable {A r f x y z c d B : Obj M}

def Segment (M : ZFCModel.{0}) (A r f x c : Obj M) : Prop :=
  M.Ordinal c.val ∧ ∀ d, mem M d c ↔ ∃ y, mem M y A ∧ hit M r y x ∧ hit M f y d

def IndexOf (M : ZFCModel.{0}) (A r x c : Obj M) : Prop :=
  ∃ f, Segment M A r f x c ∧ ∀ y, mem M y A → hit M r y x →
    ∃ d, hit M f y d ∧ (∀ e, hit M f y e → e = d) ∧ Segment M A r f y d

theorem segment_test (M : ZFCModel.{0}) (A r f x c : Nat) :
    Test M (fun s => Segment M (s A) (s r) (s f) (s x) (s c)) := by
  unfold Segment
  apply Test.both (test_ord M c)
  inner16410

theorem index_test (M : ZFCModel.{0}) (A r x c : Nat) :
    Test M (fun s => IndexOf M (s A) (s r) (s x) (s c)) := by
  unfold IndexOf
  apply Test.some; apply Test.both; apply segment_test
  apply Test.every; apply Test.imp; apply Test.atom; apply Test.imp; apply Test.atp
  apply Test.some; apply Test.both; apply Test.atp; apply Test.both
  · inner16410
  apply segment_test

theorem index_down (w : IWOrder M A.val r.val) (hx : mem M x A)
    (i : IndexOf M A r x c) (hy : mem M y A) (u : hit M r y x) :
    ∃ d, mem M d c ∧ IndexOf M A r y d := by
  obtain ⟨g,s,t⟩ := i
  obtain ⟨d,m,_,a⟩ := t y hy u
  exact ⟨d,(s.2 d).mpr ⟨_,hy,u,m⟩,g,a,
    fun z hz l => t z hz (w.2.1 _ _ _ hz hy hx l u)⟩

theorem index_range (w : IWOrder M A.val r.val) (hx : mem M x A)
    (i : IndexOf M A r x c) (m : mem M d c) :
    ∃ y, mem M y A ∧ hit M r y x ∧ IndexOf M A r y d := by
  obtain ⟨g,s,t⟩ := i
  obtain ⟨y,hy,l,b⟩ := (s.2 d).mp m
  obtain ⟨e,_,q,a⟩ := t y hy l
  rw [q d b]
  exact ⟨y,hy,l,g,a,fun z hz v => t z hz (w.2.1 _ _ _ hz hy hx v l)⟩

theorem index_graph (A r B : Obj M) (h : ∀ x, mem M x B → ∃! c, IndexOf M A r x c) :
    ∃ f i,
      (∀ x c, hit M f x c ↔ mem M x B ∧ IndexOf M A r x c) ∧
      (∀ z, mem M z f → ∃ x c, mem M x B ∧ IndexOf M A r x c ∧ z = ordPair M x c) ∧
      (∀ c, mem M c i ↔ ∃ x, mem M x B ∧ IndexOf M A r x c) := by
  let s := push A (fun _ => r)
  obtain ⟨p,e⟩ := index_test M 2 3 1 0
  have t (x y) : p.holds (mem M) (push y (push x s)) ↔ IndexOf M A r x y := e _
  obtain ⟨i,u⟩ := obj_replacement p s B (by
    intro x hx
    obtain ⟨c,m,q⟩ := h x hx
    exact ⟨c,(t x c).mpr m,fun d z => q d ((t x d).mp z)⟩)
  have test : Test M (fun v =>
      ∃ c, IndexOf M (v 2) (v 3) (v 1) c ∧ v 0 = ordPair M (v 1) c) := by
    apply Test.some; apply Test.both; apply index_test; apply Test.ordered
  obtain ⟨q,a⟩ := test
  have b (x z) : q.holds (mem M) (push z (push x s)) ↔
      ∃ c, IndexOf M A r x c ∧ z = ordPair M x c := a _
  obtain ⟨f,v⟩ := obj_replacement q s B (by
    intro x hx
    obtain ⟨c,m,l⟩ := h x hx
    refine ⟨_,(b _ _).mpr ⟨c,m,rfl⟩,fun z g => ?_⟩
    obtain ⟨d,k,rfl⟩ := (b _ _).mp g
    rw [l d k])
  have desc (z) (hz : mem M z f) :
      ∃ x c, mem M x B ∧ IndexOf M A r x c ∧ z = ordPair M x c := by
    obtain ⟨x,hx,m⟩ := (v _).mp hz
    obtain ⟨c,j,rfl⟩ := (b _ _).mp m
    exact ⟨x,c,hx,j,rfl⟩
  refine ⟨f,i,fun x c => ?_,desc,fun c =>
    (u c).trans (exists_congr fun y => and_congr Iff.rfl (t y c))⟩
  constructor
  · intro m
    obtain ⟨y,d,hy,j,k⟩ := desc _ m
    obtain ⟨rfl,rfl⟩ := hit_unique k
    exact ⟨hy,j⟩
  rintro ⟨hx,j⟩
  exact (v _).mpr ⟨x,hx,(b _ _).mpr ⟨c,j,rfl⟩⟩

theorem range_ord (w : IWOrder M A.val r.val) (sub : M.sub B.val A.val)
    (down : ∀ x y, mem M x B → mem M y A → hit M r y x → mem M y B)
    (v : ∀ c, mem M c d ↔ ∃ x, mem M x B ∧ IndexOf M A r x c) :
    M.Ordinal d.val := by
  have ord (i) (hi : M.mem i d.val) : M.Ordinal i := by
    obtain ⟨_,_,a⟩ := (v ⟨i,inL_down d.2 hi⟩).mp hi
    exact a.choose_spec.1.1
  refine ⟨?_,fun i hi => (ord i hi).1,fun i j a b => compare_ord (ord i a) (ord j b)⟩
  intro i hi j hj
  let c : Obj M := ⟨i,inL_down d.2 hi⟩
  let e : Obj M := ⟨j,inL_down c.2 hj⟩
  obtain ⟨x,hx,p⟩ := (v c).mp hi
  obtain ⟨y,hy,l,q⟩ := index_range (d := e) w (sub _ hx) p hj
  exact (v e).mpr ⟨y,down _ _ hx hy l,q⟩

theorem index_step (w : IWOrder M A.val r.val) (hx : mem M x A)
    (ih : ∀ y, mem M y A → hit M r y x → ∃! c, IndexOf M A r y c) :
    ∃! c, IndexOf M A r x c := by
  obtain ⟨p,e⟩ := Test.atp M 1 0 2
  obtain ⟨B,v⟩ := obj_separation p (push r (fun _ => x)) A
  have cut (y) : mem M y B ↔ mem M y A ∧ hit M r y x :=
    (v _).trans (and_congr Iff.rfl (e _))
  have down (y z) (m : mem M y B) (a : mem M z A) (l : hit M r z y) : mem M z B := by
    obtain ⟨b,t⟩ := (cut y).mp m
    exact (cut _).mpr ⟨a,w.2.1 _ _ _ a b hx l t⟩
  have sub : M.sub B.val A.val := fun y m => ((cut ⟨y,inL_down B.2 m⟩).mp m).1
  have h (y) (m : mem M y B) : ∃! c, IndexOf M A r y c :=
    ih y ((cut _).mp m).1 ((cut _).mp m).2
  obtain ⟨f,i,t,_,u⟩ := index_graph _ _ _ h
  have o := range_ord w sub down u
  have row {y c} (m : mem M y B) (j : IndexOf M A r y c) : Segment M A r f y c := by
    refine ⟨j.choose_spec.1.1,fun d => ?_⟩
    constructor
    · intro md
      obtain ⟨z,hz,l,n⟩ := index_range w (sub _ m) j md
      exact ⟨z,hz,l,(t _ _).mpr ⟨down _ _ m hz l,n⟩⟩
    rintro ⟨z,hz,l,b⟩
    obtain ⟨d',m',q⟩ := index_down w (sub _ m) j hz l
    obtain ⟨mb,n⟩ := (t _ _).mp b
    rw [(h z mb).unique n q]
    exact m'
  refine ⟨i,⟨f,⟨o,fun d => ?_⟩,?_⟩,fun c j => obj_ext _ _ fun d => ?_⟩
  · rw [u]
    constructor
    · rintro ⟨y,m,j⟩
      obtain ⟨a,l⟩ := (cut _).mp m
      exact ⟨y,a,l,(t _ _).mpr ⟨m,j⟩⟩
    rintro ⟨y,_,_,b⟩
    exact ⟨y,(t _ _).mp b⟩
  · intro y a l
    have m := (cut y).mpr ⟨a,l⟩
    obtain ⟨c,j,b⟩ := h y m
    exact ⟨c,(t _ _).mpr ⟨m,j⟩,fun d q => b d ((t _ _).mp q).2,row m j⟩
  rw [u]
  constructor
  · intro m
    obtain ⟨y,a,l,n⟩ := index_range w hx j m
    exact ⟨y,(cut _).mpr ⟨a,l⟩,n⟩
  rintro ⟨y,m,n⟩
  obtain ⟨a,l⟩ := (cut _).mp m
  obtain ⟨d',m',q⟩ := index_down w hx j a l
  rw [(h y m).unique n q]
  exact m'

theorem index_exists (w : IWOrder M A.val r.val) (hx : mem M x A) :
    ∃! c, IndexOf M A r x c := by
  have t : Test M (fun s => ¬∃! c, IndexOf M (s 1) (s 2) (s 0) c) := by
    unfold ExistsUnique
    apply Test.neg; apply Test.some; apply Test.both; apply index_test; apply Test.every
    apply Test.imp; apply index_test; apply Test.eq
  obtain ⟨p,e⟩ := t
  obtain ⟨S,b⟩ := obj_separation p (push A (fun _ => r)) A
  have bad (y) : mem M y S ↔ mem M y A ∧ ¬∃! c, IndexOf M A r y c :=
    (b _).trans (and_congr Iff.rfl (e _))
  have sub : M.sub S.val A.val := fun y m => ((bad ⟨y,inL_down S.2 m⟩).mp m).1
  by_contra n
  obtain ⟨y,m,l⟩ := w.2.2.2 _ S.2 sub ⟨x.val,(bad x).mpr ⟨hx,n⟩⟩
  let z : Obj M := ⟨y,inL_down S.2 m⟩
  obtain ⟨a,u⟩ := (bad z).mp m
  apply u
  apply index_step w a
  intro d v h
  by_contra q
  exact l d.val ((bad _).mpr ⟨v,q⟩) h

theorem ordinal_graph (w : IWOrder M A.val r.val) :
    ∃ i f : Obj M, M.Ordinal i.val ∧ M.Map f.val A.val i.val ∧ M.InjOn f.val A.val ∧
      M.Onto f.val A.val i.val ∧ ∀ x y, M.mem x A.val → M.mem y A.val →
        (M.atPair r.val x y ↔ M.mem (M.app f.val x) (M.app f.val y)) := by
  have h (x) (hx : mem M x A) := index_exists w hx
  obtain ⟨f,i,t,desc,v⟩ := index_graph A r A h
  have o := range_ord w (fun _ a => a) (fun _ _ _ a _ => a) v
  have app (x : Obj M) (hx : mem M x A) (c) (j : IndexOf M A r x c) :
      M.app f.val x.val = c.val := by
    apply M.laws.application _ _ _ ((t x c).mpr ⟨hx,j⟩)
    intro y m
    obtain ⟨z,d,_,k,e⟩ := desc ⟨_,inL_down f.2 m⟩ m
    have eq : M.ordered x.val y = M.ordered z.val d.val := congrArg Subtype.val e
    obtain ⟨xz,yd⟩ := ordered_inj eq
    have a : x=z := Subtype.ext xz
    subst z
    exact yd.trans (congrArg Subtype.val ((h x hx).unique k j))
  have mp : M.Map f.val A.val i.val := by
    constructor
    · intro z m
      obtain ⟨x,c,a,j,l⟩ := desc ⟨z,inL_down f.2 m⟩ m
      refine ⟨x.val,a,?_⟩
      rw [app x a c j]
      exact congrArg Subtype.val l
    intro x a
    let y : Obj M := ⟨x,inL_down A.2 a⟩
    obtain ⟨c,j,_⟩ := h y a
    rw [show M.app f.val x = c.val from app y a c j]
    exact ⟨(v _).mpr ⟨y,a,j⟩,(t y c).mpr ⟨a,j⟩⟩
  have lt (x y) (a : M.mem x A.val) (b : M.mem y A.val) (l : M.atPair r.val x y) :
      M.mem (M.app f.val x) (M.app f.val y) := by
    let u : Obj M := ⟨x,inL_down A.2 a⟩
    let z : Obj M := ⟨y,inL_down A.2 b⟩
    obtain ⟨c,j,_⟩ := h z b
    obtain ⟨d,m,q⟩ := index_down (x := z) (y := u) w b j a l
    rw [show M.app f.val x = d.val from app u a d q,show M.app f.val y = c.val from app z b c j]
    exact m
  refine ⟨i,f,o,mp,?_,?_,fun x y a b => ⟨lt x y a b,?_⟩⟩
  · intro x y a b e
    rcases w.2.2.1 x y a b with q|q|q
    · exact q
    · have u := lt _ _ a b q
      rw [e] at u
      exact (not_self M _ u).elim
    have u := lt _ _ b a q
    rw [e] at u
    exact (not_self M _ u).elim
  · intro d m
    obtain ⟨x,hx,j⟩ := (v ⟨d,inL_down i.2 m⟩).mp m
    exact ⟨x.val,hx,app x hx _ j⟩
  intro m
  rcases w.2.2.1 x y a b with e|e|e
  · subst y
    exact (not_self M _ m).elim
  · exact e
  exact (not_self M _ ((ord_mem o (mp.2 x a).1).1 _ (lt y x b a e) _ m)).elim

end IWOrder

theorem wellorder_iso_inner {A r : M.obj} (hA : InL M A) (hr : InL M r)
    (w : IWOrder M A r) : ∃ i : Obj M, M.Ordinal i.val ∧ equiL M A i.val := by
  obtain ⟨i,f,o,m,q,u,_⟩ := IWOrder.ordinal_graph (A := ⟨A,hA⟩) (r := ⟨r,hr⟩) w
  exact ⟨i,o,f.val,f.2,m,q,u⟩

theorem wellorder_iso {A r : M.obj} (hA : InL M A) (hr : InL M r)
    (w : WOrder M A r) : ∃ i : Obj M, M.Ordinal i.val ∧ equiL M A i.val :=
  wellorder_iso_inner hA hr w.toInner

end IU16410.Construct
