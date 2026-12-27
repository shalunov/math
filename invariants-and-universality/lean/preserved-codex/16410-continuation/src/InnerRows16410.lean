import InnerSyntax16410
/-! Coding initial segments of the inner cardinal enumeration. Each row
identifies the entire initial segment of smaller infinite cardinals. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Test
variable {M : ZFCModel.{0}} {i r c w f : Obj M}

def Inf (M : ZFCModel.{0}) (w c : Obj M) := cardL M c.val ∧ (c=w ∨ mem M w c)
def Row (M : ZFCModel.{0}) (w f i c : Obj M) :=
  Inf M w c ∧ ∀ d, mem M d c ∧ Inf M w d ↔ ∃ r, mem M r i ∧ hit M f r d
def Num (M : ZFCModel.{0}) (w i c : Obj M) :=
  ∃ f, Row M w f i c ∧ ∀ r, mem M r i → ∃ y, hit M f r y ∧
    (∀ z, hit M f r z → z=y) ∧ Row M w f r y

theorem inf_test (M : ZFCModel.{0}) (w i : Nat) :
    Test M (fun s => Inf M (s w) (s i)) := by
  unfold Inf;apply Test.both (test_card M i);inner16410

theorem row_test (M : ZFCModel.{0}) (w f i c : Nat) :
    Test M (fun s => Row M (s w) (s f) (s i) (s c)) := by
  unfold Row
  apply Test.both (inf_test M w c);apply Test.every;apply Test.iff
  · apply Test.both;apply Test.atom;apply inf_test
  inner16410

theorem num_test (M : ZFCModel.{0}) (w i c : Nat) :
    Test M (fun s => Num M (s w) (s i) (s c)) := by
  unfold Num;apply Test.some;apply Test.both;apply row_test
  apply Test.every;apply Test.imp;apply Test.atom;apply Test.some
  apply Test.both;apply Test.atp;apply Test.both
  · inner16410
  apply row_test

theorem obj_induct (P : Obj M → Prop) (p : Formula) (s : Nat → Obj M)
    (d : ∀ x, p.holds (mem M) (push x s) ↔ P x) (a : M.Ordinal i.val)
    (step : ∀ r, mem M r i → (∀ t, mem M t r → P t) → P r) :
    ∀ r, mem M r i → P r := by
  intro r u;by_contra n
  obtain ⟨B,b⟩ := obj_separation (.imp p .bot) s i
  have e (x) : mem M x B ↔ mem M x i ∧ ¬P x := by rw [b,Formula.holds,Formula.holds,d]
  have v : B≠emptyL M := by
    intro g; have q := (e _).mpr ⟨u,n⟩;rw [g] at q;exact M.laws.empty_spec _ q
  obtain ⟨j,l,h⟩ := obj_foundation B v
  obtain ⟨m,z⟩ := (e _).mp l
  refine z (step _ m (fun y t => ?_))
  by_contra q;exact h y t ((e _).mpr ⟨a.1 _ m _ t,q⟩)

theorem restriction (o : M.Ordinal i.val) (h : Num M w i c) (m : mem M r i) :
    ∃ y, mem M y c ∧ Num M w r y := by
  obtain ⟨g,u,t⟩ := h
  obtain ⟨y,v,_,b⟩ := t _ m
  exact ⟨y,((u.2 _).mpr ⟨_,m,v⟩).1,g,b,fun j l => t _ (o.1 _ m _ l)⟩

theorem hit_unique {x y z : Obj M} (e : ordPair M x y=ordPair M r z) : x=r ∧ y=z := by
  obtain ⟨u,v⟩ := ordered_inj (M := M) (x := x.val) (y := y.val)
    (u := r.val) (v := z.val) (congrArg Subtype.val e)
  exact ⟨Subtype.ext u,Subtype.ext v⟩

theorem graph_num (i w : Obj M) (h : ∀ r, mem M r i → ∃! c, Num M w r c) :
    ∃ f, (∀ x y, hit M f x y ↔ mem M x i ∧ Num M w x y) ∧
      ∀ z, mem M z f → ∃ x y, mem M x i ∧ Num M w x y ∧ z=ordPair M x y := by
  have t : Test M (fun s => ∃ c, Num M (s 2) (s 1) c ∧ s 0=ordPair M (s 1) c) := by
    apply Test.some;apply Test.both;apply num_test;apply Test.ordered
  obtain ⟨p,e⟩ := t
  have test (x z) : p.holds (mem M) (push z (push x (fun _ => w))) ↔
      ∃ c, Num M w x c ∧ z=ordPair M x c := e _
  obtain ⟨g,b⟩ := obj_replacement p (fun _ => w) i (by
    intro x hx
    obtain ⟨c,u,l⟩ := h x hx
    refine ⟨_,(test _ _).mpr ⟨c,u,rfl⟩,fun z q => ?_⟩
    obtain ⟨d,y,rfl⟩ := (test x z).mp q
    rw [l _ y])
  have dec (z) (u : mem M z g) : ∃ x y, mem M x i ∧ Num M w x y ∧ z=ordPair M x y := by
    obtain ⟨x,r,v⟩ := (b z).mp u
    obtain ⟨y,m,l⟩ := (test x z).mp v
    exact ⟨x,y,r,m,l⟩
  refine ⟨g,fun x y => ?_,dec⟩
  constructor
  · intro u;obtain ⟨a,b,m,l,v⟩ := dec _ u
    obtain ⟨rfl,rfl⟩ := hit_unique v
    exact ⟨m,l⟩
  exact fun z => (b _).mpr ⟨_,z.1,(test _ _).mpr ⟨_,z.2,rfl⟩⟩
end IU16410.Construct
