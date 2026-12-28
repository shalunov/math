import GridCCC1634

/-! A ground graph with internally bounded fibres covering an arbitrary
actual extension function between two checked ground sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj}
  {o a p q A B C k x y z : V.obj}

def mark (P : Poset V) (o a p x y : V.obj) :=
  InName P p (canon V o (V.ordered x y)) a

theorem markDP (c : Coded V P) (o a : V.obj) : Internal3 V (mark P o a) :=
  fun i j l => inNameDP c i (canonDF o (j.ordered l)) (DF.const _ a)

theorem seen_mark (c : Coded V P) (g : Generic P G) (h : o ∈ G) (a x y : V.obj) :
    (carrier c g o).atPair (g.name a) (inc g o x) (inc g o y) ↔
      ∃ p ∈ G, mark P o a p x y := by
  exact iff_of_eq (congrArg (fun z => g.mem z (g.name a)) (inc_ordered c g h x y).symm)

def doubleMark (P : Poset V) (o a A B p : V.obj) :=
  ∃ x y z, V.mem x A ∧ V.mem y B ∧ V.mem z B ∧ y ≠ z ∧
    mark P o a p x y ∧ mark P o a p x z

theorem doubleDP (c : Coded V P) (o a A B : V.obj) :
    DP (singleC V) (doubleMark P o a A B) := by
  unfold doubleMark
  apply DP.some
  apply DP.some
  apply DP.some
  apply DP.both
  · slots1634
  apply DP.both
  · slots1634
  apply DP.both
  · slots1634
  apply DP.both
  · unfold Ne; slots1634
  exact (markDP c o a (DF.input _).up.up.up (DF.here _).up.up (DF.here _).up).both
    (markDP c o a (DF.input _).up.up.up (DF.here _).up.up (DF.here _))

theorem unique_cone (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (m : (carrier c g o).Map (g.name a) (inc g o A) (inc g o B)) :
    ∃ p ∈ G, Misses P (doubleMark P o a A B) p := by
  obtain ⟨p,hp,d|r⟩ := ground_decides c g (doubleDP c o a A B)
  · obtain ⟨x,y,z,_,_,_,ne,i,j⟩ := d
    have l := (ordinary_laws c g h).toValOperations
    have u := (Weak.weak_map_fields l m ((seen_mark c g h _ _ _).mpr ⟨p,hp,i⟩)).2.2
    have v := (Weak.weak_map_fields l m ((seen_mark c g h _ _ _).mpr ⟨p,hp,j⟩)).2.2
    exact (ne (inc_injective c g h (u.symm.trans v))).elim
  exact ⟨p,hp,r⟩

def optionAt (P : Poset V) (o a p x y : V.obj) :=
  ∃ q, Refines P q p ∧ mark P o a q x y

theorem optionsDP (c : Coded V P) (o a p : V.obj) : Bin V (optionAt P o a p) := by
  apply DP.some
  exact (refinesDP c (DF.here _) (DF.const _ p)).both
    (markDP c o a (DF.here _) (DF.here _).up.up (DF.here _).up)

theorem fibre_bound (c : Coded V P) (cc : Chain P k)
    (u : Misses P (doubleMark P o a A B) p) (hx : V.mem x A)
    (bh : V.sub C B) (s : ∀ y, V.mem y C → optionAt P o a p x y) : V.AtMost C k := by
  obtain ⟨W,L,w,l⟩ := c
  have c : Coded V P := ⟨W,L,w,l⟩
  obtain ⟨S,t⟩ := V.defineRel C W (fun y q => Refines P q p ∧ mark P o a q x y)
    ((refinesDP c (DF.here _) (DF.const _ p)).both
      (markDP c o a (DF.here _) (DF.const _ x) (DF.here _).up))
  obtain ⟨f,fm,get⟩ := select t (by
    intro y hy
    obtain ⟨q,r,h⟩ := s _ hy
    exact ⟨q,(w q).mpr r.1,r,h⟩)
  have sep {y z b} (hy : V.mem y C) (hz : V.mem z C)
      (i : Refines P b (V.app f y)) (j : Refines P b (V.app f z)) : y = z := by
    by_contra e
    exact u b (i.trans (get _ hy).1)
      ⟨x,y,z,hx,bh _ hy,bh _ hz,e,((get _ hy).2).mono i,((get _ hz).2).mono j⟩
  obtain ⟨R,r⟩ := V.defineSet W (fun q => ∃ y, V.mem y C ∧ V.atPair f y q) (by slots1634)
  have range (y) (hy : V.mem y C) : V.mem (V.app f y) R :=
    (r _).mpr ⟨(fm.2 _ hy).1,y,hy,(fm.2 _ hy).2⟩
  have le : V.AtMost C R := by
    refine ⟨f,⟨fm.1,fun y hy => ⟨range y hy,(fm.2 _ hy).2⟩⟩,?_⟩
    intro y z hy hz eq
    exact sep hy hz (self (get _ hy).1.1) (eq ▸ self (get _ hy).1.1)
  apply IU16410.ZFCModel.trans le
  apply cc
  refine ⟨fun q hq => (w _).mp ((r q).mp hq).1,?_⟩
  rintro v t hv ht ⟨b,i,j⟩
  obtain ⟨_,y,hy,m⟩ := (r _).mp hv
  obtain ⟨_,z,hz,n⟩ := (r _).mp ht
  have ve := map_at fm m
  have te := map_at fm n
  subst v t
  exact congrArg _ (sep hy hz i j)

theorem graph_cover (c : Coded V P) (g : Generic P G) (h : o ∈ G) (cc : Chain P k)
    {f : g.Domain} (m : (carrier c g o).Map f (inc g o A) (inc g o B)) :
    ∃ r, (∀ x y, V.mem x A → V.mem y B →
      (carrier c g o).atPair f (inc g o x) (inc g o y) → V.atPair r x y) ∧
      ∀ x, V.mem x A → ∀ C, (∀ y, V.mem y C ↔ V.mem y B ∧ V.atPair r x y) → V.AtMost C k := by
  obtain ⟨a,rfl⟩ := (readback g).2.1 f
  obtain ⟨p,hp,u⟩ := unique_cone c g h m
  obtain ⟨r,t⟩ := V.defineRel A B (optionAt P o a p) (optionsDP c o a p)
  refine ⟨r,?_,?_⟩
  · intro x y hx hy mark
    obtain ⟨q,hq,m⟩ := (seen_mark c g h a _ _).mp mark
    obtain ⟨w,_,l,j⟩ := g.directed p hp q hq
    exact (t.2 _ _ hx hy).mpr ⟨w,l,InName.mono m j⟩
  · intro x hx C b
    exact fibre_bound c cc u hx (fun _ hy => ((b _).mp hy).1) fun y hy =>
      (t.2 _ _ hx ((b _).mp hy).1).mp ((b _).mp hy).2

end IU1634.Native
