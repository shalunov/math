import IU881Tests
/-! The vote and injection checks are total relative to the fixed
base oracle, even for a nonstandard program and witness. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}

variable {R T V W D₀ : Fn M}

theorem rebuild_comp (u : Computes o G) (v : Computes o L) :
    Computes o (fun i => rebuild (G i) (L i)) :=
  Computes.tab (r:=fun i j => bool (look (G i) j)) v
    (((u.ap ident.left).look ident.right).bool)

theorem cap_comp (u : Computes o G) (v : Computes o L) :
    Computes o (fun i => cap (G i) (L i)) :=
  ((Computes.tab (r:=fun _ _ => 1) u (kon _)).pair
    (Computes.tab (r:=fun _ _ => 1) v (kon _))).succ

theorem mask_comp (u : Computes o G) (v : Computes o L) :
    tests o (fun i => Mask (G i) (L i)) :=
  (tests.lt v u.left).and (tests.eq (u.look v) (kon _)).neg

theorem refused_comp (a : Computes o G) (t m : N M)
    (i : Computes o R) (b : Computes o B) (n : Computes o T) (w : Computes o W) :
    tests o (fun z => refused G t m (R z) (B z) (T z) (W z)) := by
  apply tests.and (tests.eq w (rebuild_comp w n))
  apply tests.and (mask_comp (kon _) (rebuild_comp w (kon _)))
  apply tests.bounded n.succ
  exact (tests.eq (a.ap ((i.ap ident.left).pair (rebuild_comp (w.ap ident.left) ident.right)))
    (b.ap ident.left).succ).neg

theorem slot_comp (a : Computes o G) (k t m : N M)
    (i : Computes o R) (b : Computes o B) (n : Computes o T) (w : Computes o W) :
    tests o (fun z => rawSlot G k t m (R z) (B z) (T z) (W z)) :=
  (tests.eq w (w.left.pair w.right)).and ((refused_comp a t m i b n w.left).and
    (tests.eq w.right (rebuild_comp w.right (kon _))))

theorem checks_comp (a : Computes o G) (k t m : N M)
    (i : Computes o R) (b : Computes o B) (n : Computes o T) (w : Computes o W) :
    tests o (fun z => checks G k t m (R z) (B z) (T z) (W z)) := by
  have l := ident.left (o:=o)
  have r := ident.right (o:=o)
  have capTest := cap_comp n (kon k)
  apply tests.and (tests.lt n (kon _)).neg
  apply tests.bounded capTest
  apply tests.imp (slot_comp a k t m (i.ap l) (b.ap l) (n.ap l) r)
  have e := (w.ap l).look r
  apply tests.and (tests.eq e (rebuild_comp e (n.ap l)))
  apply tests.bounded (capTest.ap l)
  apply tests.imp (slot_comp a k t m (i.ap l.left) (b.ap l.left) (n.ap l.left) r)
  exact (tests.eq (e.ap l) ((w.ap l.left).look r)).imp (tests.eq l.right r)

def proposal (G : Fn M) (k t m i v : N M) :=
  checks G k t m i (lo v) (lo (hi v)) (hi (hi v))

theorem proposal_test (a : Computes o G) (k t m : N M) :
    tests o (fun u => proposal G k t m (lo u) (hi u)) :=
  checks_comp a k t m ident.left ident.right.left ident.right.right.left ident.right.right.right

theorem read_search {P : N M → N M → Prop}
    (h : tests o (fun u => P (lo u) (hi u))) (e : ∀ i, ∃ j, P i j) :
    ∃ L, Computes o L ∧ ∀ i, P i (L i) := by
  obtain ⟨g,d,v⟩ := h
  let q := fun i j => g (cp i j) = 0
  have b (i j) : q i j ↔ P i j := by simp only [q,v,lo_cp,hi_cp]
  have u (i) : LocalPred M (q i) := fun j =>
    ((FnV.fixed d.1).call ((Num.const i).cp j)).eq (Num.const 0)
  have t (i) := min_spec (u i) ((exists_congr (b i)).mpr (e i))
  exact ⟨fun i => minim (q i),d.search (fun i => t i),fun i => (b i _).mp (t i).1⟩

end IU881.Freeze
