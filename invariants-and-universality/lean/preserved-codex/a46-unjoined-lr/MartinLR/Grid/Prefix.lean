import MartinLR.Grid.Subseries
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

namespace Schedule.Issue
open Computes
variable {o : Fn M} {X Y w : Real M}

/-- Stage s reads a prefix of length s. The fixed search code f
    receives only that word and the three numbers s, k, p. -/
def run (f : Fn M) (X : Real M) (i : N M) := f (cp (Cyl X (lo i)) i)

theorem runPC (u : Computes (IU823FO.bit w) f) (X : Real M) :
    Computes (IU823FO.bit (join w X)) (run f X) := by
  have a : Computes (IU823FO.bit (join w X)) (IU823FO.bit w) := join_l _ _
  have b : Computes (IU823FO.bit (join w X)) (IU823FO.bit X) := join_r _ _
  have c := Computes.tab (r:=fun _ => IU823FO.bit X) ident.left (b.ap ident.right)
  exact (a.trans u).ap (c.pair ident)

def prefixTable (f : Fn M) (b s : N M) := issued (run f (sample b)) (lo b) s

theorem paySample {B T K P L : Fn M} (u : Computes o f)
    (b : Computes o B) (s : Computes o T) (k : Computes o K) (p : Computes o P)
    (n : Computes o L) :
    Computes o (fun i => pay (run f (sample (B i))) (T i) (K i) (P i) (L i)) := by
  have z := s.pair (k.pair p)
  have c := Computes.tab (r:=fun i => IU823FO.bit (sample (B i))) z.left
    (samplePC (b.ap ident.left) ident.right)
  have r := u.ap (c.pair z)
  refine (((Check.eq r.left (kon 1)).both (Check.eq r.right.left n)).choose
    (pricePC k r.right.right s) (kon 0)).cong (fun i => ?_)
  simp only [pay,read,active,lengthOf,depthOf,run,Cyl,lo_cp]

theorem rowSample {B T K L : Fn M} (u : Computes o f)
    (b : Computes o B) (s : Computes o T) (k : Computes o K) (n : Computes o L) :
    Computes o (fun i => row (run f (sample (B i))) (T i) (K i) (L i)) :=
  Weighted.sigmaPC (F:=fun i p => pay (run f (sample (B i))) (T i) (K i) p (L i)) s
    (paySample u (b.ap ident.left) (s.ap ident.left) (k.ap ident.left)
      ident.right (n.ap ident.left))

theorem prefixPC (u : Computes (IU823FO.bit w) f) : Weighted.Effective w (prefixTable f) :=
  Weighted.sigmaPC (F:=fun i k => row (run f (sample (lo i))) (hi i) k (lo (lo i))) ident.right
    (rowSample u ident.left.left ident.left.right ident.right ident.left.left.left)

structure Search (w : Real M) (f : Fn M) : Prop where
  comp : Computes (IU823FO.bit w) f
  valid : ∀ X, ∃ E : Entries M, Sound E (run f X)
  localTicket : ∀ X Y n, Agree X Y n → Replay (run f X) (run f Y) n

theorem Search.semi (u : Search w f) (X : Real M) :
    Weighted.Semimeasure (join w X) (issued (run f X)) := by
  obtain ⟨E,h⟩ := u.valid X
  exact semimeasure (runPC u.comp X) h

theorem Search.prefix (u : Search w f) (X : Real M) (n s : N M) :
    prefixTable f (Cyl X n) s = issued (run f X) n s := by
  have h := agreeCyl (sample_mem (Cyl X n))
  unfold prefixTable
  rw [show lo (Cyl X n) = n from lo_tab _ _]
  exact replay (u.localTicket _ _ _ (fun i e => (h i e).symm)) (u.localTicket _ _ _ h) s

/-- A single w-effective table of prefix weights simultaneously
    represents the semimeasures on every tape. Its first argument
    is the word itself. No access to the rest of the tape occurs. -/
theorem uniform (u : Search w f) :
    Weighted.Effective w (prefixTable f) ∧
    ∀ X, Weighted.Semimeasure (join w X) (fun n s => prefixTable f (Cyl X n) s) := by
  refine ⟨prefixPC u.comp,fun X => ?_⟩
  simp only [u.prefix]
  exact u.semi X
end Schedule.Issue

end MartinLR.Grid
