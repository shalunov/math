import ModelNat16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X : Type u} {C : M.Ctx X}
namespace N
def Law (s : N M → N M → N M) : Prop :=
  ∀ {Y : Type u} {D : M.Ctx Y} {f g : Y → N M}, DN D f → DN D g →
    DN D (fun x => s (f x) (g x))

def Record (s : N M → N M → N M) (a b : N M) (r : M.obj) :=
  M.Map r M.omega M.omega ∧ M.atPair r M.empty b.val ∧
    ∀ i j : N M, M.atPair r i.val j.val → M.atPair r i.next.val (s a j).val

theorem record_dp {s : N M → N M → N M} (h : Law s)
    {f g : X → N M} {t : X → M.obj} (a : DN C f) (b : DN C g) (c : DF C t) :
    DP C (fun x => Record s (f x) (g x) (t x)) := by
  unfold Record
  apply DP.both
  · dn16410
  apply DP.both
  · dn16410
  apply DP.allN
  apply DP.allN
  apply DP.imp
  · dn16410; exact c.up.up
  apply DP.atPair
  · exact c.up.up
  · dn16410
  exact DF.valN (h a.up.up (DN.read (DF.here _)))

theorem start {s : N M → N M → N M} (h : Law s) (a b : N M) :
    ∃ r, Record s a b r := by
  obtain ⟨t,d⟩ := M.defineRel M.omega M.omega
    (fun x y => y = (s a (read M x)).val)
    (DP.eq (DF.here _) (DF.valN (h (DN.const _ a) (DN.read (DF.here _).up))))
  obtain ⟨ht,e⟩ := d.map fun x _ =>
    ⟨_,(s a (read M x)).nat,rfl,fun _ _ p => p⟩
  obtain ⟨r,g,j,u⟩ := M.iterate ht b.nat
  refine ⟨r,g,j,fun i k v => u _ _ _ _ v ?_ rfl⟩
  have w : M.app t k.val = (s a (read M k.val)).val := e _ k.nat
  rw [read_val] at w
  exact w ▸ (ht.2 _ k.nat).2

def seq {s : N M → N M → N M} (h : Law s) (a b : N M) :=
  Classical.choose (start h a b)

theorem data {s : N M → N M → N M} (h : Law s) (a b : N M) :
    Record s a b (seq h a b) := Classical.choose_spec (start h a b)

def recN {s : N M → N M → N M} (h : Law s) (a b i : N M) : N M :=
  ⟨_,((data h a b).1.2 _ i.nat).1⟩

theorem rec_pair {s : N M → N M → N M} (h : Law s) (a b i : N M) :
    M.atPair (seq h a b) i.val (recN h a b i).val := ((data h a b).1.2 _ i.nat).2

theorem rec_zero {s : N M → N M → N M} (h : Law s) (a b : N M) :
    recN h a b 0 = b := ext (map_at (data h a b).1 (data h a b).2.1)
theorem rec_next {s : N M → N M → N M} (h : Law s) (a b i : N M) :
    recN h a b i.next = s a (recN h a b i) :=
  ext (map_at (data h a b).1 ((data h a b).2.2 _ _ (rec_pair h a b i)))

theorem rec_graph {s : N M → N M → N M} (h : Law s) {a b : N M} {r : M.obj}
    (e : Record s a b r) (i : N M) : M.atPair r i.val (recN h a b i).val := by
  refine ind (P := fun n => M.atPair r n.val (recN h a b n).val) ?_ ?_ ?_ i
  · apply DP.atPair
    · exact DF.const _ _
    · dn16410
    · exact DF.image (DF.valN (DN.read (DF.input M))) (data h a b).1
        (fun x => (read M x).nat)
  · rw [rec_zero]; exact e.2.1
  · intro n ih
    rw [rec_next]
    exact e.2.2 n _ ih
end N
open N
theorem DN.recN {s : N M → N M → N M} (h : Law s)
    {a b i : X → N M} (d : DN C a) (e : DN C b) (u : DN C i) :
    DN C (fun x => N.recN h (a x) (b x) (i x)) := by
  apply DF.graph
  have q : DP (bindC C) (fun x => ∃ r, Record s (a x.1) (b x.1) r ∧
      M.atPair r (i x.1).val x.2) := by
    apply DP.some
    exact (record_dp h d.up.up e.up.up (DF.here _)).both
      (DP.atPair (DF.here _) (DF.valN u.up.up) (DF.here _).up)
  apply q.congr
  intro x
  exact ⟨fun ⟨r,t,p⟩ => (map_at t.1 p).symm.trans (map_at t.1 (rec_graph h t _)),
    fun v => ⟨_,data h _ _,v.symm ▸ rec_pair h _ _ _⟩⟩

theorem stepL (M : ZFCModel.{u}) : Law (fun (_ y : N M) => y.next) :=
  fun _ q => DN.next q
instance : Add (N M) := ⟨fun a b => N.recN (s := fun (_ y : N M) => y.next) (stepL M) a a b⟩
theorem DN.add {f g : X → N M} (a : DN C f) (b : DN C g) :
    DN C (fun x => f x + g x) := DN.recN (s := fun (_ y : N M) => y.next) (stepL M) a a b
theorem plusL (M : ZFCModel.{u}) : Law (fun (x y : N M) => y+x) :=
  fun p q => DN.add q p
instance : Mul (N M) := ⟨fun a b => N.recN (s := fun (x y : N M) => y+x) (plusL M) a 0 b⟩
theorem DN.mul {f g : X → N M} (a : DN C f) (b : DN C g) :
    DN C (fun x => f x * g x) := DN.recN (s := fun (x y : N M) => y+x) (plusL M) a (DN.const _ 0) b

namespace N
theorem add0 (a : N M) : a + 0 = a := rec_zero (s := fun (_ y : N M) => y.next) (stepL M) _ _
theorem addS (a b : N M) : a + b.next = (a+b).next := rec_next (s := fun (_ y : N M) => y.next) (stepL M) _ _ _
theorem mul0 (a : N M) : a * 0 = 0 := rec_zero (s := fun (x y : N M) => y+x) (plusL M) a _
theorem mulS (a b : N M) : a * b.next = a*b + a := rec_next (s := fun (x y : N M) => y+x) (plusL M) _ _ _
end N
end IU16410.ZFCModel
