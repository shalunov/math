import MartinLR.Grid.Geometry
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 130000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

def flat (A W : N M) (v : N M → Fn M) (j : N M) :=
  sigma A (fun a => sigma W (fun b => if a*W+b = j then v a b else 0))

def Family (A : Ctx M Γ) (v : Γ → N M → Fn M) :=
  Num A.up.up (fun z => v z.1.1 (asN M z.1.2) (asN M z.2))

theorem flatD {V : Γ → N M → Fn M} {J : Γ → N M}
    (n m : N M) (u : Family A V) (j : Num A J) :
    Num A (fun z => flat n m (V z) (J z)) := by
  let a := Num.norm (IU823FO.V.last A)
  let b := Num.norm (IU823FO.V.last A.up)
  have v : Num A.up.up (fun z => if asN M z.1.2*m+asN M z.2 = J z.1.1 then
      V z.1.1 (asN M z.1.2) (asN M z.2) else 0) :=
    Num.cond (((timesD a.up (Num.const m)).add b).eq j.up.up) u (Num.const 0)
  have t := sigmaD (A:=A.up) (F:=fun z y => if asN M z.2*m+y = J z.1 then
      V z.1 (asN M z.2) y else 0) (Num.const m) v
  exact sigmaD (A:=A) (F:=fun z x => sigma m
    (fun y => if x*m+y = J z then V z x y else 0)) (Num.const n) t

theorem flat_entry {V : N M → Fn M} (u : Matrix V) (a : i < n) (b : j < m) :
    flat n m V (i*m+j) = V i j := by
  let q := fun x y => if x*m+y = i*m+j then V x y else 0
  have d : Matrix q := fun x y => Num.cond
    (((timesD x (Num.const m)).add y).eq (Num.const _)) (u x y) (Num.const _)
  have c (z : N M) : Inside (fun h => if z = h then V i j else 0) :=
    graph_exists (Num.cond ((Num.const _).eq (Num.norm (IU823FO.V.root M))) (Num.const _) (Num.const _))
  refine (sigma_eq (d.total m) (c i) ?_).trans (singleton_sum i _ n a)
  intro x _
  by_cases hx : i = x
  · subst x
    rw [ite_eq_left rfl]
    refine (sigma_eq (d.row i) (c j) ?_).trans (singleton_sum j _ m b)
    intro y _
    by_cases h : j = y
    · subst y; simp only [q,ite_true]
    have z : i*m+y ≠ i*m+j := fun e => h (cancel e.symm)
    simp only [q,ite_eq_right z,ite_eq_right h]
  rw [ite_eq_right hx]
  refine (sigma_eq (d.row x) (inside_const 0) ?_).trans (times_zero m)
  intro y hy
  exact ite_eq_right (fun e => hx (uniqueIndex b hy e.symm))

/-- An integer numerator table on actual canonical monograph word codes.
    Zero padding is used for absent leaves and out-of-alphabet words. -/
structure Tables (M : Model.{u}) where
  leaves : N M
  words : N M
  weight : N M → Fn M
  len : N M → Fn M
  prob : N M → N M → Fn M
  score : Real M → Fn M
  wD : Matrix weight
  lD : Matrix len
  pD : ∀ {Γ : Type u} {A : Ctx M Γ} {I J W : Γ → N M},
    Num A I → Num A J → Num A W → Num A (fun z => prob (I z) (J z) (W z))
  sD : ∀ {Γ : Type u} {A : Ctx M Γ} {X : Γ → Real M} {I : Γ → N M},
    RV A X → Num A I → Num A (fun z => score (X z) (I z))

namespace Tables
variable (U : Tables M)

def payload (i j w : N M) := U.weight i j * U.prob i j w
def witness (i k _j w : N M) := earlier (U.score (sample w)) i k

theorem payloadD (i : N M) : Matrix (U.payload i) :=
  fun j w => timesD (U.wD (Num.const _) j) (U.pD (Num.const _) j w)
theorem witnessD (i k : N M) : Matrix (U.witness i k) :=
  fun _ w => Num.cond ((Num.const k).lt (Num.const i))
    (U.sD (sampleD w) (Num.const k)) (Num.const _)

def book : Layout.Book M where
  slots := U.leaves*U.words
  weight i := flat U.leaves U.words (U.payload i)
  trace z k := flat U.leaves U.words (U.witness (lo z) k) (hi z)
  wt := by
    intro Γ A I J i j
    let l := (Num.norm (IU823FO.V.last A)).up
    let w := Num.norm (IU823FO.V.last A.up)
    exact flatD (V:=fun z => U.payload (I z)) _ _
      (timesD (U.wD i.up.up l) (U.pD i.up.up l w)) j
  tr := by
    intro Γ A I J z k
    let w := Num.norm (IU823FO.V.last A.up)
    exact flatD (V:=fun t => U.witness (lo (I t)) (J t)) _ _
      (Num.cond (k.up.up.lt z.lo.up.up) (U.sD (sampleD w) k.up.up) (Num.const _)) z.hi

theorem slot_weight (i : N M) (a : j < U.leaves) (h : k < U.words) :
    U.book.weight i (j*U.words+k) = U.weight i j * U.prob i j k :=
  flat_entry (V:=U.payload i) (U.payloadD i) a h

theorem slot_trace (i : N M) (a : j < U.leaves) (h : k < U.words) :
    U.book.trace (cp i (j*U.words+k)) = earlier (U.score (sample k)) i := by
  funext x
  simp only [book,lo_cp,hi_cp]
  exact flat_entry (V:=U.witness i x) (U.witnessD i x) a h

theorem score_in (x : Real M) : Inside (U.score x) :=
  graph_exists (U.sD (RV.const _) (Num.norm (IU823FO.V.root M)))

theorem prob_in (i j : N M) : Inside (U.prob i j) :=
  graph_exists (U.pD (Num.const _) (Num.const _) (Num.norm (IU823FO.V.root M)))

theorem prefix_in (x : Real M) (i : N M) :
    Inside (fun j => U.weight i j * U.prob i j (Cyl x (U.len i j))) := by
  let t := Num.norm (IU823FO.V.root M)
  exact graph_exists (timesD (U.wD (Num.const _) t)
    (U.pD (Num.const _) t (cylD (RV.const _) (U.lD (Num.const _) t))))

end Tables

end MartinLR.Grid
