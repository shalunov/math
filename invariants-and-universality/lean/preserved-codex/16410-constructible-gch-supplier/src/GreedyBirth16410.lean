import GreedyUnion16410

/-! Coherent restriction of one class order. Rank priority is by the least
literal level containing an object. Objects of equal birth rank are compared
by the stage order at precisely that rank. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}}

def Birth (M : ZFCModel.{0}) (x i : Obj M) :=
  Least M (fun j => M.mem x.val (L M j)) i.val

def Priority (M : ZFCModel.{0}) (R : Obj M → Obj M → Obj M → Prop) (x y : Obj M) :=
  ∃ i j, Birth M x i ∧ Birth M y j ∧ (mem M i j ∨ i=j ∧ R i x y)

namespace Birth
variable {i j k x y z : Obj M}

theorem exists_rank (x : Obj M) : ∃ i, Birth M x i := by
  obtain ⟨a,m,_⟩ := least_ord (P := fun j => M.mem x.val (L M j))
    (DP.mem (DF.const _ _) (L_df (DF.input M))) x.2
  exact ⟨⟨a,inL_ordinal m.1⟩,m⟩

theorem unique (h : Birth M x i) (b : Birth M x j) : i=j := by
  rcases obj_compare (x := i) (y := j) h.1 b.1 with c|c|c
  · exact c
  · exact (b.2.2 _ c h.2.1).elim
  exact (h.2.2 _ c b.2.1).elim

theorem occurs_test (lit : ∀ i j : Nat, Test M (fun s =>
    M.Ordinal (s i).val ∧ (s j).val=L M (s i).val)) (i x : Nat) :
    Test M (fun s => M.Ordinal (s i).val ∧ M.mem (s x).val (L M (s i).val)) := by
  have t : Test M (fun s => ∃ A : Obj M,
      (M.Ordinal (s i).val ∧ A.val=L M (s i).val) ∧ mem M (s x) A) := by
    apply Test.some; apply Test.both; apply lit; apply Test.atom
  apply t.congr
  intro s
  constructor
  · rintro ⟨A,⟨o,e⟩,m⟩
    rw [← e]
    exact ⟨o,m⟩
  rintro ⟨o,m⟩
  exact ⟨⟨_,inL_level o⟩,⟨o,rfl⟩,m⟩

theorem test (lit : ∀ i j : Nat, Test M (fun s =>
    M.Ordinal (s i).val ∧ (s j).val=L M (s i).val)) (x i : Nat) :
    Test M (fun s => Birth M (s x) (s i)) := by
  have t : Test M (fun s => (M.Ordinal (s i).val ∧ M.mem (s x).val (L M (s i).val)) ∧
      ∀ j, mem M j (s i) → ¬ (M.Ordinal j.val ∧ M.mem (s x).val (L M j.val))) := by
    apply Test.both (occurs_test lit i x)
    apply Test.every; apply Test.imp; apply Test.atom; apply Test.neg; apply occurs_test lit
  apply t.congr
  intro s
  constructor
  · rintro ⟨⟨o,m⟩,a⟩
    exact ⟨o,m,fun j b u => a ⟨j,inL_down (s i).2 b⟩ b ⟨ord_mem o b,u⟩⟩
  exact fun h => ⟨⟨h.1,h.2.1⟩,fun _ m u => h.2.2 _ m u.2⟩

end Birth

namespace Priority
variable {R : Obj M → Obj M → Obj M → Prop} {x y z i j k : Obj M}

theorem test (test : ∀ i x y : Nat, Test M (fun s => R (s i) (s x) (s y)))
    (lit : ∀ i j : Nat, Test M (fun s => M.Ordinal (s i).val ∧ (s j).val=L M (s i).val))
    (x y : Nat) : Test M (fun s => Priority M R (s x) (s y)) := by
  unfold Priority
  apply Test.some; apply Test.some; apply Test.both; apply Birth.test lit
  apply Test.both; apply Birth.test lit
  apply Test.either; apply Test.atom; apply Test.both; apply Test.eq; apply test

theorem compare (h : Birth M x i) (b : Birth M y j) :
    Priority M R x y ↔ mem M i j ∨ i=j ∧ R i x y := by
  constructor
  · rintro ⟨a,d,u,v,m⟩
    rw [h.unique u,b.unique v]
    exact m
  exact fun m => ⟨i,j,h,b,m⟩

variable (localOrder : ∀ i : Obj M, M.Ordinal i.val → ∃ r : Obj M,
  IWOrder M (L M i.val) r.val ∧ ∀ x y : Obj M, hit M r x y ↔ R i x y)
include localOrder

theorem irrefl (x : Obj M) : ¬Priority M R x x := by
  obtain ⟨i,a⟩ := Birth.exists_rank x
  obtain ⟨r,w,t⟩ := localOrder i a.1
  intro u
  rcases (compare a a).mp u with m|⟨_,m⟩
  · exact not_self M _ m
  exact w.1 _ a.2.1 ((t _ _).mpr m)

theorem trans (a : Priority M R x y) (b : Priority M R y z) : Priority M R x z := by
  obtain ⟨i,h⟩ := Birth.exists_rank x
  obtain ⟨j,m⟩ := Birth.exists_rank y
  obtain ⟨k,n⟩ := Birth.exists_rank z
  apply (compare h n).mpr
  rcases (compare h m).mp a with u|⟨rfl,u⟩ <;>
    rcases (compare m n).mp b with v|⟨rfl,v⟩
  · exact .inl (n.1.1 _ v _ u)
  · exact .inl u
  · exact .inl v
  obtain ⟨r,w,t⟩ := localOrder i h.1
  exact .inr ⟨rfl,(t x z).mp (w.2.1 _ _ _ h.2.1 m.2.1 n.2.1
    ((t _ _).mpr u) ((t _ _).mpr v))⟩

theorem total (x y : Obj M) : x=y ∨ Priority M R x y ∨ Priority M R y x := by
  obtain ⟨i,h⟩ := Birth.exists_rank x
  obtain ⟨j,m⟩ := Birth.exists_rank y
  rcases obj_compare (x := i) (y := j) h.1 m.1 with rfl|u|u
  · obtain ⟨r,w,t⟩ := localOrder i h.1
    rcases w.2.2.1 _ _ h.2.1 m.2.1 with e|e|e
    · exact .inl (Subtype.ext e)
    · exact .inr (.inl ((compare h m).mpr (.inr ⟨rfl,(t _ _).mp e⟩)))
    exact .inr (.inr ((compare m h).mpr (.inr ⟨rfl,(t _ _).mp e⟩)))
  · exact .inr (.inl ((compare h m).mpr (.inl u)))
  exact .inr (.inr ((compare m h).mpr (.inl u)))

theorem minimum (S : Obj M) (ne : ∃ x, mem M x S) :
    ∃ x, mem M x S ∧ ∀ y, mem M y S → ¬Priority M R y x := by
  obtain ⟨z,hz⟩ := ne
  obtain ⟨a,o,m⟩ := z.2
  let P := fun i => ∃ x, M.mem x S.val ∧ M.mem x (L M i)
  have dp : DP (singleC M) P := DP.some ((DP.mem (DF.here _) (DF.const _ _)).both
    (DP.mem (DF.here _) (L_df DF.input1)))
  obtain ⟨k,⟨ok,⟨b,u,v⟩,t⟩,_⟩ := least_ord dp ⟨a,o,z.val,hz,m⟩
  let i : Obj M := ⟨k,inL_ordinal ok⟩
  let A : Obj M := ⟨L M k,inL_level ok⟩
  obtain ⟨B,e⟩ := obj_separation (.mem 0 1) (fun _ => A) S
  have eq (x) : mem M x B ↔ mem M x S ∧ M.mem x.val (L M k) := e _
  have sub : M.sub B.val (L M k) := fun x p => ((eq ⟨x,inL_down B.2 p⟩).mp p).2
  obtain ⟨r,w,l⟩ := localOrder i ok
  obtain ⟨x,d,g⟩ := w.2.2.2 _ B.2 sub
    ⟨b,(eq ⟨b,inL_down S.2 u⟩).mpr ⟨u,v⟩⟩
  let X : Obj M := ⟨x,inL_down B.2 d⟩
  obtain ⟨p,q⟩ := (eq X).mp d
  have h : Birth M X i := ⟨ok,q,fun j e f => t j e ⟨_,p,f⟩⟩
  refine ⟨X,p,fun y hy c => ?_⟩
  obtain ⟨j,hj⟩ := Birth.exists_rank y
  rcases (compare hj h).mp c with f|⟨e,f⟩
  · exact t _ f ⟨_,hy,hj.2.1⟩
  subst j
  exact g _ ((eq y).mpr ⟨hy,hj.2.1⟩) ((l _ _).mpr f)

end Priority

/-- Every two level restrictions agree on their common domain because
they both restrict the same class formula, with priority by first birth. -/
theorem coherent_order (R : Obj M → Obj M → Obj M → Prop)
    (test : ∀ i x y : Nat, Test M (fun s => R (s i) (s x) (s y)))
    (localOrder : ∀ i : Obj M, M.Ordinal i.val → ∃ r : Obj M,
      IWOrder M (L M i.val) r.val ∧ ∀ x y : Obj M, hit M r x y ↔ R i x y)
    (lit : ∀ i j : Nat, Test M (fun s => M.Ordinal (s i).val ∧ (s j).val=L M (s i).val)) :
    ∃ less : Obj M → Obj M → Prop,
      (∀ x y : Nat, Test M (fun s => less (s x) (s y))) ∧
      ∀ i : M.obj, M.Ordinal i → ∃ r, InL M r ∧ IWOrder M (L M i) r ∧
        ∀ x y : Obj M, M.mem x.val (L M i) → M.mem y.val (L M i) →
          (M.atPair r x.val y.val ↔ less x y) := by
  have t := Priority.test test lit
  refine ⟨Priority M R,t,fun i o => ?_⟩
  let A : Obj M := ⟨L M i,inL_level o⟩
  have q : Test M (fun s => ∃ x y, mem M x (s 1) ∧ mem M y (s 1) ∧
      s 0=ordPair M x y ∧ Priority M R x y) := by
    apply Test.some; apply Test.some; apply Test.both; apply Test.atom
    apply Test.both; apply Test.atom; apply Test.both; apply Test.ordered; apply t
  obtain ⟨p,e⟩ := q
  obtain ⟨r,b⟩ := obj_separation p (fun _ => A) (powerL M (powerL M A))
  have hit_spec (x y) (a : mem M x A) (c : mem M y A) :
      hit M r x y ↔ Priority M R x y := by
    have h : p.holds (mem M) (push (ordPair M x y) (fun _ => A)) ↔
        ∃ u v, mem M u A ∧ mem M v A ∧ ordPair M x y=ordPair M u v ∧ Priority M R u v := e _
    unfold hit
    rw [b,h,and_iff_right (pair_bound a c)]
    constructor
    · rintro ⟨u,v,_,_,d,m⟩
      obtain ⟨rfl,rfl⟩ := hit_unique d
      exact m
    exact fun m => ⟨x,y,a,c,rfl,m⟩
  have w : IWO M A r := by
    refine ⟨fun x h j => Priority.irrefl localOrder x ((hit_spec _ _ h h).mp j),?_,?_,?_⟩
    · intro x y z a c d u v
      exact (hit_spec x z a d).mpr (Priority.trans localOrder
        ((hit_spec x y a c).mp u) ((hit_spec y z c d).mp v))
    · intro x y a c
      rw [hit_spec _ _ a c,hit_spec _ _ c a]
      exact Priority.total localOrder x y
    intro S sub ne
    obtain ⟨x,m,g⟩ := Priority.minimum localOrder S ne
    exact ⟨x,m,fun y a u => g y a ((hit_spec _ _ (sub _ a) (sub _ m)).mp u)⟩
  exact ⟨_,r.2,w.out,hit_spec⟩

end IU16410.Construct.GreedyOrder
