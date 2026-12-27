import IU873Pack
/-! An enumeration witnessing finiteness is an internal bijection.
No choice of degree representatives is used to pack the random bits. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


structure Listing (M : Model.{u}) (S : M.obj) where
  m : N M
  positive : 0 < m
  graph : M.obj
  maps : Maps M m.v S graph
  injective : ∀ r t : N M, r < m → t < m →
    read M graph r.v = read M graph t.v → r = t
  onto : ∀ j, M.mem j S → ∃ r : N M, r < m ∧ read M graph r.v = j

namespace Listing
variable {S : M.obj} (l : Listing M S)

def index (r : N M) := asN M (read M l.graph r.v)

theorem indexD (h : Num A i) : Num A (fun t => l.index (i t)) :=
  Num.norm ((V.const _).rd h.v)

theorem index_val (u : M.sub S M.omega) {r} (h : r < l.m) :
    (l.index r).v = read M l.graph r.v :=
  congrArg N.v (asN_v (⟨_,u _ (l.maps.2 _ h)⟩ : N M))

theorem index_mem (u : M.sub S M.omega) {r} (h : r < l.m) : M.mem (l.index r).v S := by
  rw [l.index_val u h]; exact l.maps.2 _ h

theorem index_onto (j : N M) (h : M.mem j.v S) : ∃ r, r < l.m ∧ l.index r = j := by
  obtain ⟨r,v,t⟩ := l.onto _ h
  exact ⟨r,v,by rw [index,t,asN_v]⟩

def rank (j : N M) := pick 0 fun r => r < l.m ∧ l.index r = j

theorem rankD (h : Num A i) : Num A (fun t => l.rank (i t)) := by
  let r := Num.norm (V.last A)
  exact Num.pick (r:=fun t r => r < l.m ∧ l.index r = i t)
    ((r.lt (Num.const _)).and ((l.indexD r).eq h.up))

theorem rank_index (u : M.sub S M.omega) {r} (h : r < l.m) :
    l.rank (l.index r) = r := by
  apply pick_spec (p:=fun t => t < l.m ∧ l.index t = l.index r) ⟨h,rfl⟩
  intro j v
  apply l.injective _ _ v.1 h
  rw [← l.index_val u v.1,← l.index_val u h,v.2]

def slots (u : M.sub S M.omega) : Slots M where
  f t := cp (l.index (lo (splitAtN l.m t))) (hi (splitAtN l.m t))
  g v := pos l.m (l.rank (lo v)) (hi v)
  hf := by
    let t := splitD l.m (Num.norm (V.root M))
    exact graph_exists ((l.indexD t.lo).cp t.hi)
  hg := by
    let v := Num.norm (V.root M)
    exact graph_exists ((offsetD l.m v.hi).add (l.rankD v.lo))
  back t := by
    have e := split_inv l.positive t
    rw [lo_cp,hi_cp,l.rank_index u e.1,e.2]

def rows (z : Real M) (r : N M) := IU881.row M z (l.index r)

def packed (z : Real M) := woven l.m (l.rows z)

theorem rowsD (z : Real M) : FamilyR M (l.rows z) :=
  fun d => rowV (RV.const _) (l.indexD d)

theorem packed_eq (u : M.sub S M.omega) (z : Real M) :
    l.packed z = (l.slots u).sample z := by
  apply Real.by_bit
  intro t
  rw [packed,woven_bit (l.rowsD z),Slots.sample_bit,rows,row_sample,Slots.sample_bit]
  rfl

theorem packed_fair (u : M.sub S M.omega) (P : Real M → Prop) :
    Fair M (fun a => P (l.packed a)) ↔ Fair M P := by
  simp only [l.packed_eq u]
  exact (l.slots u).fair_equiv P

theorem packed_row (z : Real M) {r} (h : r < l.m) (i : N M) :
    bit (l.packed z) (pos l.m r i) = bit z (cp (l.index r) i) := by
  rw [packed,woven_read (l.rowsD z) h,rows,row_sample,Slots.sample_bit]
  rfl

theorem packed_le (u : M.sub S M.omega) (z y : Real M) :
    TLe (l.packed z) y ↔ ∀ j : N M, M.mem j.v S → TLe (IU881.row M z j) y := by
  rw [packed,woven_lub (l.rowsD z) l.positive]
  constructor
  · intro h j t
    obtain ⟨r,v,rfl⟩ := l.index_onto j t
    exact h r v
  · exact fun h _ t => h _ (l.index_mem u t)

end Listing
end IU873
