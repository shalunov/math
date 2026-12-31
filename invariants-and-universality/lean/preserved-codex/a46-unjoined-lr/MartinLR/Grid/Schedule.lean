import MartinLR.Grid.Clopen
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open Computes FirstJump.Minima.Internal
variable {w X Z D d' A' : Real M}

namespace Alphabet
def listing (M : Model.{u}) := (all (M:=M) (fun _ => 0)).choose

theorem computes (o : Fn M) : Computes o (listing M) :=
  (kon 0).trans (all (M:=M) (fun _ => 0)).choose_spec.1

theorem lists (n : N M) : Lists (Level n) (pow n) (look (listing M n)) :=
  (all (M:=M) (fun _ => 0)).choose_spec.2 n
end Alphabet

namespace Clopen
variable (L : Clopen d')

def cube (i : N M) : Coins (pow (L.width i)) := L.coins (f:=Alphabet.listing M) Alphabet.lists i
def score (D : Real M) (i : N M) :=
  Energy.mass (L.cube i) (fun x => bit (L.hit i (Cyl D (L.n i)) x))

theorem leaf (D : Real M) (i : N M)
    (h : let R := L.report (Alphabet.computes (IU823FO.bit d'))
      ∀ j, j < pow (R.len i) → R.words i j = Cyl D (R.len i) →
        pow (R.exp i)*R.scores i j ≤ R.den i) :
    pow (L.r i)*L.score D i ≤ pow (L.width i) := by
  have a := Alphabet.computes (IU823FO.bit d')
  obtain ⟨j,l,e⟩ := ((Alphabet.lists (L.n i)).2 (Cyl D (L.n i))).mp ⟨D,rfl⟩
  have b := h j l ((L.report_words a i j).trans e)
  rw [L.report_scores a Alphabet.lists] at b
  simp only [event,e] at b
  exact b
end Clopen

/-- The single chronological positive reader is used twice. The first
    test uses the prescribed observation times g over A'. The requests
    use w alone, with the appropriate finite tape prefix. The leaf
    bound uses only d' and the actual clopen reports. -/
theorem schedule_estimates (m : RandomMinimum (join w X) Z)
    (a : TLe (join w X) A') (t : Computes (IU823FO.bit A') g)
    (z : MartinLof A' Z) (y : MartinLof d' D) :
    ∃ e, (∀ d b, (∃ s, First (join w X) e d b s) ↔ b ≤ Cubical.rank Z d) ∧
    ∀ f : Fn M, Reader.Positive w f →
    ∃ P : Weighted.Table M, Weighted.Effective w P ∧
      (∀ Y, Weighted.Semimeasure (join w Y) (fun n s => P (Cyl Y n) s)) ∧
    ∀ L : Clopen d', ∀ C : N M, ∃ b, ∀ k, b ≤ S k →
      (∀ T : Tree M, T.Data (join w X) Z D e (S k) →
        Reader.Appears T X k f →
        (∀ i, i ≤ T.last → g (T.lengths i) = (T.row i).inspect) →
        T.Prices (fun n s => P (Cyl X n) s) C → T.Fails D) ∧
      pow (L.r (S k))*L.score D (S k) ≤ pow (L.width (S k)) := by
  obtain ⟨e,h,v⟩ := estimates m z y
  refine ⟨e,h,fun f u => ?_⟩
  have q := Reader.search u
  obtain ⟨c,s⟩ := Issue.uniform q
  obtain ⟨E,hE⟩ := u.coherent X
  obtain ⟨r,comp,budget,exp⟩ := Clock.exists_test (Reader.inspectPC u a e t)
    (fun k r hr => ⟨E,Reader.history w hE hr _ _⟩)
  refine ⟨_,c,s,fun L C => ?_⟩
  have alg := Alphabet.computes (IU823FO.bit d')
  obtain ⟨b,rp⟩ := v _ comp budget (L.report alg) (L.from_table alg Alphabet.lists) (2*C)
  refine ⟨b,fun k l => ⟨?_,L.leaf D _ (rp _ l).2⟩⟩
  intro T data app obs cost
  apply (rp _ l).1 T data (T.cost_bound q data (Reader.tickets app) cost)
  exact Clock.trace (Reader.inspectPC u a e t) (Reader.history w hE (exp k) _ _)
    (exp k) data (Reader.trace app w obs)
end Schedule

end MartinLR.Grid
