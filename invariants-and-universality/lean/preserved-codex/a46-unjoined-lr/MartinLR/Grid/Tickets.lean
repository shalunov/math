import MartinLR.Grid.Price
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 270000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Issue
open Computes
variable {p s : N M} {E : Entries M} {X : Real M}

/-- One ticket per canonical position, before the choice of ending.
    A completed search returns cp 1 (cp n depth). A waiting search
    has first coordinate zero. -/
def read (f : Fn M) (s k p : N M) := f (cp s (cp k p))
def active (v : N M) := lo v = 1
def lengthOf (v : N M) := lo (hi v)
def depthOf (v : N M) := hi (hi v)

structure Sound (E : Entries M) (f : Fn M) : Prop where
  keep : ∀ s k p, active (read f s k p) → read f (S s) k p = read f s k p
  history : ∀ s k p, active (read f s k p) →
    let d := depthOf (read f s k p)
    d ≤ s ∧ ∃ X, E.Path d (S k) p X

def pay (f : Fn M) (s k p n : N M) :=
  let v := read f s k p
  if active v ∧ lengthOf v = n then price k (depthOf v) s else 0

def row (f : Fn M) (s k n : N M) := sigma s (fun p => pay f s k p n)
def issued (f : Fn M) (n s : N M) := sigma s (fun k => row f s k n)

theorem payPC {o B K P L : Fn M} (u : Computes o f)
    (s : Computes o B) (k : Computes o K) (p : Computes o P) (n : Computes o L) :
    Computes o (fun i => pay f (B i) (K i) (P i) (L i)) := by
  have r := u.ap (s.pair (k.pair p))
  refine (((Check.eq r.left (kon 1)).both (Check.eq r.right.left n)).choose
    (pricePC k r.right.right s) (kon 0)).cong (fun i => ?_)
  simp only [pay,read,active,lengthOf,depthOf]
  split <;> rename_i a <;> simp [a]

theorem rowPC {o B K L : Fn M} (u : Computes o f)
    (s : Computes o B) (k : Computes o K) (n : Computes o L) :
    Computes o (fun i => row f (B i) (K i) (L i)) :=
  Weighted.sigmaPC (F:=fun i p => pay f (B i) (K i) p (L i)) s
    (payPC u (s.ap ident.left) (k.ap ident.left) ident.right (n.ap ident.left))

theorem issuedPC (u : Computes (IU823FO.bit X) f) : Weighted.Effective X (issued f) :=
  Weighted.sigmaPC (F:=fun i k => row f (hi i) k (lo i)) ident.right
    (rowPC u ident.left.right ident.right ident.left.left)

theorem payD {B K P L : Γ → N M} (u : Computes (IU823FO.bit X) f)
    (s : Num A B) (k : Num A K) (p : Num A P) (n : Num A L) :
    Num A (fun z => pay f (B z) (K z) (P z) (L z)) := by
  let v := (FnV.fixed u.1).call (s.cp (k.cp p))
  have y := (pricePC (o:=IU823FO.bit X) ident.left ident.right.left ident.right.right).1
  have a := (FnV.fixed y).call (k.cp (v.hi.hi.cp s))
  simp only [lo_cp,hi_cp] at a
  exact Num.cond ((v.lo.eq (Num.const _)).and (v.hi.lo.eq n)) a (Num.const _)

theorem rowD {B K L : Γ → N M} (u : Computes (IU823FO.bit X) f)
    (s : Num A B) (k : Num A K) (n : Num A L) :
    Num A (fun z => row f (B z) (K z) (L z)) :=
  sigmaD (F:=fun z p => pay f (B z) (K z) p (L z)) s
    (payD u s.up k.up (Num.norm (V.last A)) n.up)

theorem support (z : E.Path d k p X) (t : d ≤ s) :
    pow s ≤ pow d * size (E.Path s k p) s := by
  have v : Region M (E.Path d k p) := sectionR (E.pathD d k) p
  have x : 1 ≤ size (E.Path d k p) d :=
    (Card.one (P:=fun w => w = Cyl X d) (fun _ => Iff.rfl)).subset (size_card v _)
      (fun _ e => ⟨X,e,z⟩)
  have a := size_mono v (sectionR (E.pathD s k) p) s (by
    rintro Y ⟨c,g⟩
    refine ⟨c,fun i l => ?_⟩
    obtain ⟨u,b,q⟩ := g i l
    exact ⟨u,ll b t,q⟩)
  refine ll ?_ (mul_lle _ a)
  obtain ⟨b,rfl⟩ := apart t
  rw [size_scale v (E.pathLocal _ _ _) _,←power_right,mul_eq,plus_eq,powPlus]
  exact mul_lle _ (by
    have q := mul_rle x (pow b)
    rw [←mul_eq,times_comm 1,times_one] at q
    exact q)

theorem rate (h : Sound E f) (v : active (read f s k p)) :
    S k*S (S k)*price k (depthOf (read f s k p)) s ≤ size (E.Path s (S k) p) s := by
  obtain ⟨b,X,w⟩ := h.history _ _ _ v
  let d := depthOf (read f s k p)
  apply dropL (pow_pos d)
  have r := ll (exact_price k d s).1 (support w b)
  unfold factor at r
  exact ll (.inl (by dsimp [d];grind)) r

theorem plus_step (u : Inside f) (v : Inside g)
    (w : ∀ i, i < s → ev (f i) ≤ g i) : ev (sigma s f) ≤ sigma (S s) g := by
  rw [sigmaS v]
  apply ll _ (leP _ _)
  change sigma s f + sigma s f ≤ sigma s g
  rw [←sum_add u u]
  exact sigma_mono (fnPlus u u) v w

theorem pay_up (h : Sound E f) (s k p n : N M) :
    ev (pay f s k p n) ≤ pay f (S s) k p n := by
  unfold pay
  dsimp only
  split
  next v =>
    rw [h.keep _ _ _ v.1,ite_eq_left v]
    exact growing _ _ _
  rw [show ev (0:N M) = 0 from p0 _]
  exact zle _

theorem issued_up (u : Computes (IU823FO.bit X) f) (h : Sound E f) (n s : N M) :
    ev (issued f n s) ≤ issued f n (S s) := by
  apply plus_step (rowPC u (kon _) ident (kon _)).1 (rowPC u (kon _) ident (kon _)).1
  intro k _
  exact plus_step (payPC u (kon _) (kon _) ident (kon _)).1
    (payPC u (kon _) (kon _) ident (kon _)).1 (fun p _ => pay_up h _ _ p _)

end Schedule.Issue

end MartinLR.Grid
