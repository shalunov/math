import MartinLR.Grid.Trace
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Reader
open Computes
open RR.Internal.Cubical
variable {X Y w : Real M} {s p : N M} {E : Entries M}

/-- At tree S k, p lists its k preceding terminal positions and j
    is the current leaf position. The positive record packs the
    parent depth, dyadic word, requested length and right endpoint. -/
def index (k s p j : N M) := cp k (cp s (cp p j))
def read (f : Fn M) (X : Real M) (k s p j : N M) :=
  f (cp (Cyl X s) (index k s p j))

def present (v : N M) := lo v = 1
def parent (v : N M) := lo (hi v)
def word (v : N M) := lo (hi (hi v))
def depth (v : N M) := lo (word v)
def len (v : N M) := lo (hi (hi (hi v)))
def right (v : N M) := hi (hi (hi (hi v)))

/-- Local invariants for a reader at a single tape. The geometry
    refers to one realizable branch of the nested dyadic subdivision. -/
structure Coherent (E : Entries M) (f : Fn M) (X : Real M) : Prop where
  progress : ∀ k s p j, present (read f X k s p j) →
    ∀ t, s ≤ t → ∀ i, i ≤ j → read f X k t p i = read f X k s p i
  geometry : ∀ k s p j, present (read f X k s p j) →
    let v := read f X k s p j
    p < s ∧ j < s ∧ depth v ≤ s ∧
    (∀ r, RootExponent (S k) r → parent v+r ≤ depth v) ∧
    ∃ Y, E.Path (parent v) k p Y ∧ E.has k p j (depth v) (rank Y (depth v))

structure Positive (w : Real M) (f : Fn M) : Prop where
  comp : Computes (IU823FO.bit w) f
  coherent : ∀ X, ∃ E : Entries M, Coherent E f X
  locality : ∀ X Y k s p j, present (read f X k s p j) →
    Agree X Y (len (read f X k s p j)) →
      read f X k s p j = read f Y k s p j

def previous (k p : N M) := tab k (look p)
def canonical (k p : N M) := p = previous (S k) p

def append (k p j : N M) := tab (S k) (fun i => if i < k then look p i else j)

theorem append_at (k p j : N M) :
    canonical k (append k p j) ∧ look (append k p j) k = j ∧
      previous k (append k p j) = previous k p := by
  let a := fun i => if i < k then look p i else j
  have u : Inside a := by
    let i := Num.norm (V.root M)
    exact graph_exists (Num.cond (i.lt (Num.const _)) ((Num.const _).look i) (Num.const _))
  refine ⟨tab_mono_eq u (Lottery.look_in _) (fun i hi => (look_tab u hi).symm),?_,?_⟩
  · exact (look_tab u (next k)).trans (ite_eq_right (ir _))
  apply tab_mono_eq (Lottery.look_in _) (Lottery.look_in _)
  intro i hi
  exact (look_tab u (ltS.mpr (le_of_lt hi))).trans (ite_eq_left hi)

theorem prefix_eq (p : N M) (l : i ≤ k) : previous i (previous k p) = previous i p := by
  apply tab_mono_eq (Lottery.look_in _) (Lottery.look_in _)
  intro j hi
  exact look_tab (Lottery.look_in p) (tll hi l)

theorem extend_path (a : canonical k p) (q : E.Path b k (previous k p) Y)
    (t : b ≤ d) (z : E.has k (previous k p) (look p k) d (rank Y d)) :
    E.Path d (S k) p Y := by
  refine ⟨a,fun i hi => ?_⟩
  rcases ltS.mp hi with rfl|l
  · exact ⟨_,refl _,z⟩
  obtain ⟨s,x,w⟩ := q.2 i l
  change E.has i (previous i (previous k p)) (look (previous k p) i) s (rank Y s) at w
  rw [prefix_eq p (le_of_lt l),show look (previous k p) i = look p i from
    look_tab (Lottery.look_in p) l] at w
  exact ⟨s,ll x t,w⟩

theorem previousPC {o K P : Fn M} (k : Computes o K) (p : Computes o P) :
    Computes o (fun z => previous (K z) (P z)) :=
  Computes.tab (r:=fun z => look (P z)) k ((p.ap ident.left).look ident.right)

def ticket (k p v : N M) :=
  if canonical k p ∧ present v then cp 1 (cp (len v) (depth v)) else 0

def requests (f : Fn M) (i : N M) :=
  let s := lo (hi i)
  let k := lo (hi (hi i))
  let p := hi (hi (hi i))
  ticket k p (f (cp (lo i) (index k s (previous k p) (look p k))))

theorem requestsPC {o : Fn M} (u : Computes o f) : Computes o (requests f) := by
  have s := ident (o:=o) |>.right.left
  have k := ident (o:=o) |>.right.right.left
  have p := ident (o:=o) |>.right.right.right
  have v := u.ap (ident.left.pair (k.pair (s.pair ((previousPC k p).pair (p.look k)))))
  refine (((Check.eq p (previousPC k.succ p)).both (Check.eq v.left (kon 1))).choose
    ((kon 1).pair (v.right.right.right.left.pair v.right.right.left.left)) (kon 0)).cong
      (fun i => ?_)
  simp only [requests,ticket,canonical,present,depth,word,len,index]
  split
  next a => exact (ite_eq_left a).symm
  next a => exact (ite_eq_right a).symm

theorem read_requests (f : Fn M) (X : Real M) (s k p : N M) :
    Issue.read (Issue.run (requests f) X) s k p =
      ticket k p (read f X k s (previous k p) (look p k)) := by
  simp only [Issue.read,Issue.run,requests,read,lo_cp,hi_cp]

theorem ticket_valid {v : N M} (h : Issue.active (ticket k p v)) :
    canonical k p ∧ present v := by
  unfold ticket at h
  split at h
  next a => exact a
  have z : lo (0:N M) = 0 := by
    rcases lo_le (0:N M) with e|e
    · exact e
    exact False.elim (lt0 _ e)
  exact False.elim (nz (z.symm.trans h).symm)
end Schedule.Reader

end MartinLR.Grid
