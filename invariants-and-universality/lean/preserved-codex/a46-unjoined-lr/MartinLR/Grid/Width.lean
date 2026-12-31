import MartinLR.Grid.Catalogue
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 290000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Catalogue
variable (H : Catalogue w) {D A₀ T T' : Real M} {L J : Fn M}

def weight (X : Real M) (n j l : N M) :=
  if n ≤ l ∧ j ≤ n then H.use (keyAt X n j l) else 0
def extent (X : Real M) (n j s : N M) := sigma (S s) (H.weight X n j)
def cap (X : Real M) (n a s : N M) := sigma (S a) (fun j => H.extent X n j s)

theorem weightPC (u : Computes o (IU823FO.bit w)) (x : Computes o (IU823FO.bit X))
    (n : Computes o F) (j : Computes o G) (l : Computes o L) :
    Computes o (fun i => H.weight X (F i) (G i) (L i)) := by
  refine (((Check.le n l).both (Check.le j n)).choose
    ((u.trans H.usePC).ap (keyPC x n j l)) (kon 0)).cong (fun i => ?_)
  unfold weight
  split <;> rfl

theorem extentPC (u : Computes o (IU823FO.bit w)) (x : Computes o (IU823FO.bit X))
    (n : Computes o F) (j : Computes o G) (s : Computes o L) :
    Computes o (fun i => H.extent X (F i) (G i) (L i)) :=
  Weighted.sigmaPC (F:=fun i => H.weight X (F i) (G i)) s.succ
    (H.weightPC u x (n.ap ident.left) (j.ap ident.left) ident.right)

theorem capPC (u : Computes o (IU823FO.bit w)) (x : Computes o (IU823FO.bit X))
    (n : Computes o F) (a : Computes o G) (s : Computes o L) :
    Computes o (fun i => H.cap X (F i) (G i) (L i)) :=
  Weighted.sigmaPC (F:=fun i j => H.extent X (F i) j (L i)) a.succ
    (H.extentPC u x (n.ap ident.left) ident.right (s.ap ident.left))

theorem covers (X : Real M) {l : N M} (a' : j ≤ a) (h : j ≤ n) (z : n ≤ l) (b : l ≤ s) :
    H.use (keyAt X n j l) ≤ H.cap X n a s := by
  have u : Computes (IU823FO.bit (join w X)) (IU823FO.bit w) := join_l _ _
  have x : Computes (IU823FO.bit (join w X)) (IU823FO.bit X) := join_r _ _
  have d := Weighted.summand (H.weightPC u x (kon n) (kon j) ident).1 (ltS.mpr b)
  have e := Weighted.summand (H.extentPC u x (kon n) ident (kon s)).1 (ltS.mpr a')
  exact ll (.inl (show H.weight X n j l = _ from ite_eq_left (And.intro z h)).symm) (ll d e)

def readTable (X A₀ : Real M) (f : Fn M) (z : N M) :=
  let n := lo (f (lo (lo z)))
  let t := hi (lo z)
  let j := lo (hi z)
  let l := lo (hi (hi z))
  let b := hi (hi (hi z))
  H.query A₀ (sample t) (keyAt X n j l) b

def observe (u : TLe (join w X) Y) (a : TLe A₀ Y) (v : Computes (IU823FO.bit Y) f)
    (h : Journal.HeaderRule f) : Observations Y where
  n i := lo (f i)
  r i := lo (hi (f i))
  a i := lo (hi (hi (f i)))
  stop i := hi (hi (hi (f i)))
  width i := H.cap X (lo (f i)) (lo (hi (hi (f i)))) (hi (hi (hi (f i))))
  table := H.readTable X A₀ f
  nPC := v.left
  rPC := v.right.left
  aPC := v.right.right.left
  sPC := v.right.right.right
  wPC := H.capPC ((join_l _ _).trans u) ((join_r _ _).trans u)
    v.left v.right.right.left v.right.right.right
  tPC := H.queryPC ((join_l _ _).trans u) a
    (keyPC ((join_r _ _).trans u) (v.ap ident.left.left).left ident.right.left ident.right.right.left)
    ident.left.right ident.right.right.right
  rule := h

theorem reads (u : TLe (join w X) Y) (a : TLe A₀ Y) (v : Computes (IU823FO.bit Y) f)
    (h : Journal.HeaderRule f) (T : Real M) (i : N M) :
    let O := H.observe u a v h
    ∀ j, j ≤ O.a i → j ≤ O.n i → ∀ l, O.n i ≤ l → l ≤ O.stop i → ∀ b, Level (O.n i) b →
      (O.accepts (O.address i T) j l b ↔ H.admits X A₀ T (O.n i) j l b) := by
  intro O j g m l t z b e
  have w' : H.use (keyAt X (O.n i) j l) ≤ O.width i := H.covers X g m t z
  have eq := H.equal (keyAt X (O.n i) j l)
    (T:=T) (T':=sample (Cyl T (O.width i)))
    (fun r u _ => agreeCyl (sample_mem (Cyl T (O.width i))) r (tll u w')) b A₀
  rw [admits,and_iff_right e,eq]
  unfold Observations.accepts Observations.address
  change H.readTable _ _ _ _ = 1 ↔ _
  simp only [readTable,lo_cp,hi_cp]
  rfl
end Catalogue
end Schedule.Replay
end MartinLR.Grid
