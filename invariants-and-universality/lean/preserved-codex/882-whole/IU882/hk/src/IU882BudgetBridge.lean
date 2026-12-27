import IU882WordBridge
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Fair
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}

open IU821FO
variable {n k w : N M} {s : M.obj} {B O : Real M}

def Matches (B O : Real M) (n : N M) := ∀ w : N M, Mark B n w ↔ M.mem w.v O.v
def paid (O : Real M) (k : N M) (s : M.obj) :=
  ∃ w, M.mem w.v O.v ∧ lo w ≤ k ∧ Cylinder w (view M s)
def Capacity (B : Real M) (n : N M) :=
  ∀ k, ∃ e : M.obj,
    (∀ u, Slot B n k u → Level k (val M e u)) ∧
    ∀ u v, Slot B n k u → Slot B n k v → val M e u = val M e v → u = v

theorem paid_hit (a : Matches B O n) (b : paid O k s) : Hit B n k (spelling k s) := by
  obtain ⟨w,h,e,t⟩ := b
  exact ⟨_,rfl,w,e,(a w).mpr h,t⟩
theorem hit_paid (a : Matches B O n) (b : Hit B n k w) : paid O k (segment k w).v := by
  obtain ⟨x,rfl,t,l,h,g⟩ := b
  refine ⟨t,(a _).mp h,l,?_⟩
  rw [view_eq]
  exact Baire.cyl_ext g ((segAgree k x).mono l)

def indexPair (n k : N M) (s t : M.obj) := cp (spelling k s) (spelling n t)
def subsets (n k u : N M) :=
  M.ordered (segment k (lo u)).v (segment n (hi u)).v

theorem slot_ok {t} (a : Matches B O n) (b : paid O k s) :
    Slot B n k (indexPair n k s t) :=
  ⟨_,_,rfl,paid_hit a b,_,rfl⟩
theorem from_slot {u} (b : Slot B n k u) :
    Hit B n k (lo u) ∧ Level n (hi u) := by
  obtain ⟨w,v,rfl,a,e⟩ := b
  rwa [lo_cp,hi_cp,and_iff_left e]
theorem unpairSlot {u} (b : Slot B n k u) :
    indexPair n k (segment k (lo u)).v (segment n (hi u)).v = u := by
  obtain ⟨⟨x,l,_⟩,e⟩ := from_slot b
  rw [indexPair,toWord (show Level k (lo u) from ⟨_,l⟩),toWord e,split_all]
theorem subsets_index {t} (h : M.sub s k.v) (a : M.sub t n.v) :
    subsets n k (indexPair n k s t) = M.ordered s t := by
  rw [subsets,indexPair,lo_cp,hi_cp,fromWord h,fromWord a]

theorem to_capacity (a : Matches B O n) (d : Budget O n) : Capacity B n := by
  intro k
  obtain ⟨g,u,v⟩ := d k
  let F := fun i => spelling k (read M g (subsets n k i))
  have h : Inside F := by
    have i := Num.norm (V.root M)
    apply graph_exists
    exact dSpell (Num.const _) ((V.const _).rd
      ((dSegment (Num.const _) i.lo).v.ord (dSegment (Num.const _) i.hi).v))
  obtain ⟨e,t⟩ := h
  refine ⟨e,fun i _ => ?_,fun i j r s eq => ?_⟩
  · rw [t.val_eq]; exact ⟨_,rfl⟩
  · rw [t.val_eq,t.val_eq] at eq
    have I := hit_paid a (from_slot r).1
    have J := hit_paid a (from_slot s).1
    have l := u _ _ (seg_sub _ _) (seg_sub n (hi i)) I
    have m := u _ _ (seg_sub _ _) (seg_sub n (hi j)) J
    have w := congrArg (fun x => (segment k x).v) eq
    unfold F subsets at w
    rw [fromWord l,fromWord m] at w
    obtain ⟨x,y⟩ := v _ _ _ _ (seg_sub _ _) (seg_sub _ _) (seg_sub _ _) (seg_sub _ _) I J w
    have q := unpairSlot r
    rw [x,y] at q
    exact q.symm.trans (unpairSlot s)

theorem to_budget (a : Matches B O n) (d : Capacity B n) : Budget O n := by
  intro k
  obtain ⟨e,u,v⟩ := d k
  let F := fun z => (segment k (val M e (indexPair n k (First M z) (Second M z)))).v
  have h : V (base M) F := by
    have i := V.root M
    exact (dSegment (Num.const _) (Num.val (V.const _)
      ((dSpell (Num.const _) (vFirst i)).cp (dSpell (Num.const _) (vSecond i))))).v
  let X := M.power (M.power (M.sUnion (M.pair (M.power k.v) (M.power n.v))))
  obtain ⟨g,f⟩ := replace X ((V.root _).ord h)
  have j : GraphOn M X g F := f
  have atPair {s t} (l : M.sub s k.v) (m : M.sub t n.v) :
      read M g (M.ordered s t) = (segment k (val M e (indexPair n k s t))).v := by
    rw [at_read j (pair_bound ((M.power_spec _ _).mpr l) ((M.power_spec _ _).mpr m))]
    unfold F; rw [first_ord,second_ord]
  refine ⟨g,fun _ _ l m _ => ?_,fun s t r z l m i j b c eq => ?_⟩
  · rw [atPair l m]; exact seg_sub _ _
  · rw [atPair l m,atPair i j] at eq
    have w := congrArg (spelling k) eq
    rw [toWord (u _ (slot_ok (t:=t) a b)),toWord (u _ (slot_ok (t:=z) a c))] at w
    have t' := congrArg (subsets n k) (v _ _ (slot_ok a b) (slot_ok a c) w)
    rw [subsets_index l m,subsets_index i j] at t'
    exact op_inj t'

theorem budget_iff (a : Matches B O n) : Budget O n ↔ Capacity B n :=
  ⟨to_capacity a,to_budget a⟩
end IU882.Fair
