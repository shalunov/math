import MartinLR.Grid.Sort
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 275000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open Computes RR.Internal.Cubical

/-- Finite full descriptions, indexed by call, suffix prefix,
    dyadic exponent, observation length and canonical target word.
    There is no list of chosen words in the input. -/
structure Observations (X : Real M) where
  n : Fn M
  r : Fn M
  a : Fn M
  stop : Fn M
  width : Fn M
  table : Fn M
  nPC : Computes (IU823FO.bit X) n
  rPC : Computes (IU823FO.bit X) r
  aPC : Computes (IU823FO.bit X) a
  sPC : Computes (IU823FO.bit X) stop
  wPC : Computes (IU823FO.bit X) width
  tPC : Computes (IU823FO.bit X) table
  rule : ∀ i, 8*(i+r i+S (3*a i)+4) ≤ n i

namespace Observations
variable {X : Real M} (O : Observations X)
def accepts (u j l w : N M) := O.table (cp u (cp j (cp l w))) = 1
def seen (u w : N M) :=
  ∃ j, j < S (O.a (lo u)) ∧ j ≤ O.n (lo u) ∧
    ∃ l, l < S (O.stop (lo u)) ∧ O.n (lo u) ≤ l ∧ O.accepts u j l w
def words (u w : N M) := Level (O.n (lo u)) w ∧ O.seen u w

theorem seenPC (a : Computes (IU823FO.bit X) f) (b : Computes (IU823FO.bit X) g) :
    Check (IU823FO.bit X) (fun z => O.seen (f z) (g z)) := by
  unfold seen
  apply checkSome _ (O.aPC.ap a.left).succ
  apply Check.both (Check.le ident.right (O.nPC.ap (a.ap ident.left).left))
  apply checkSome _ (O.sPC.ap (a.ap ident.left).left).succ
  apply Check.both (Check.le (O.nPC.ap (a.ap ident.left.left).left) ident.right)
  exact Check.eq (O.tPC.ap ((a.ap ident.left.left).pair
    (ident.left.right.pair (ident.right.pair (b.ap ident.left.left))))) (kon _)

def alphabet (M : Model.{u}) := (Lex.codes (M:=M) (fun _ => 0)).choose
theorem alphabetPC (o : Fn M) : Computes o (alphabet M) :=
  (kon 0).trans (Lex.codes (M:=M) (fun _ => 0)).choose_spec.1
theorem alphabetCodes : Lex.Codes (alphabet M) :=
  (Lex.codes (M:=M) (fun _ => 0)).choose_spec.2

def atIndex (u i : N M) := alphabet M (cp (O.n (lo u)) i)
def flag (x : N M) :=
  let u := lo x
  let w := O.atIndex u (hi x)
  cp (bit (O.seen u w)) w

theorem flagPC : Computes (IU823FO.bit X) O.flag := by
  have a := (alphabetPC (IU823FO.bit X)).ap ((O.nPC.ap ident.left.left).pair ident.right)
  have t := O.seenPC ident.left a
  refine (((t.choose (kon 1) (kon 0))).pair a).cong (fun i => ?_)
  simp only [flag,atIndex,bit]
  split <;> rename_i h <;> simp only [h,ite_true,ite_false]

theorem flag_at (u i : N M) :
    lo (O.flag (cp u i)) = bit (O.seen u (O.atIndex u i)) ∧
    hi (O.flag (cp u i)) = O.atIndex u i := by
  simp only [flag,lo_cp,hi_cp]
  exact ⟨trivial,trivial⟩

def list (u : N M) := Lex.scan O.flag u (pow (O.n (lo u)))
theorem listPC : Computes (IU823FO.bit X) O.list :=
  Lex.scanPC O.flagPC ident (powerPC (O.nPC.ap ident.left))

theorem sorted (u) : Lex.ordered (O.n (lo u)) (O.list u) := by
  apply Lex.sorted O.flagPC
  intro i h _
  rw [(O.flag_at u i).2]
  exact (alphabetCodes _ _ h).2

theorem lists (u : N M) : Lists (O.words u) (lo (O.list u)) (look (O.list u)) := by
  refine ⟨Lex.inj (O.sorted _),fun w => ?_⟩
  have d (i) := O.flag_at u i
  change O.words u w ↔ Walk.contains (O.list u) w
  rw [list,Lex.contains_scan O.flagPC]
  constructor
  · rintro ⟨l,t⟩
    have e : O.atIndex u (number (O.n (lo u)) w) = w := Lex.recovers alphabetCodes l
    refine ⟨number (O.n (lo u)) w,rank_bound _ _,?_,(d _).2.trans e⟩
    rw [(d _).1,e,bit_eq t]
  rintro ⟨i,h,t,q⟩
  rw [(d _).2] at q
  rw [(d _).1,q] at t
  refine ⟨q ▸ (alphabetCodes _ _ h).1,?_⟩
  exact Classical.byContradiction fun v => nz (t.symm.trans (bit_ne v))

def clopen : Clopen X where
  n := O.n
  r := O.r
  h := fun i => S (3*O.a i)
  width := O.width
  list := O.list
  nPC := O.nPC
  rPC := O.rPC
  hPC := (mulPC (kon _) O.aPC).succ
  wPC := O.wPC
  lPC := O.listPC
  rule := O.rule
  valid := fun i v _ => ⟨O.words (cp i v),O.lists _,fun _ e => by
    have h := e.1
    rw [lo_cp] at h
    exact h⟩
end Observations
end Schedule

end MartinLR.Grid
