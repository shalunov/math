import MartinLR.Transfer.Slots
import MartinLR.Transfer.CountingSigns

/-! Deterministic argument at a fixed input. Propagation is computed
without the extra score test. The sign rule enforces that test. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting Spacing
open RR.Internal.Listing.Lottery.Shift.Energy (tally_eq)
namespace Signs
variable {L k f track : Fn M} {Y : N M → N M → Real M} {V : N M → N M → Prop}
  {n j h w B quota width t : N M} {D x : Real M}

def nextWord (L : Fn M) (Y : N M → N M → Real M) (V : N M → N M → Prop)
    (h w j u : N M) :=
  advance L Y V h (endAt w (S j)) (midAt w j) (midAt w (S j)) u

def tested (s : Fn M) (threshold u : N M) := if threshold<s u then u else 0

def trackCount (f k track : Fn M) (x : Real M) (j : N M) :=
  count (atBit f x (k j)) (track j) (bit x (k j))

structure Interval (L : Fn M) (Y : N M → N M → Real M) (V : N M → N M → Prop)
    (n h B w : N M) (D : Real M) : Prop where
  order : ∀ i j, i≤j → L i≤L j
  lens : Inside L
  entries : Entries Y
  listed : SeqDef M V
  pruned : Pruned L Y V h
  last : Listed L Y V D h (4*B)
  spaced : Spaced w n B
  safe : ¬Ambiguous L Y (4*B) h n w

theorem follows (a : Interval L Y V n h B w D)
    (d : Inside track) (init : track 0 = parent L D (midAt w 0))
    (link : ∀ i, i<n → track (S i) = nextWord L Y V h w i (track i)) :
    ∀ i, i≤n → track i = parent L D (midAt w i) := by
  apply IU823FO.D.ind (r:=fun i => i≤n → track i = parent L D (midAt w i))
  · let i := Num.norm (IU823FO.V.root M)
    let j := (Num.const (hi w)).add (timesD i (Num.const (radius w+radius w)))
    exact (i.le (Num.const _)).imp (((FnV.fixed d).call i).eq
      (cylD (RV.const _) ((FnV.fixed a.lens).call (j.cut (Num.const _)))).s)
  · exact fun _ => init
  intro i e b
  have g := Sle.mp b
  rw [link i g,e (le_of_lt g)]
  exact midpoint a.spaced a.entries a.listed a.order a.pruned a.last a.safe g

/-- The slot records contain only arguments at the fixed input,
including the outputs for both hypothetical signs. The actual side is
verified against the unique-prefix procedure and (1). -/
structure Tape (L : Fn M) (Y : N M → N M → Real M) (V : N M → N M → Prop)
    (n h w width t : N M) (D x : Real M) (f k : Fn M) (scores : N M → Fn M) : Prop where
  slots : Inside k
  spaced : ∀ i, i<n → k i < k (S i)
  outside : ∀ i, i<k n → (∀ j, j<n → i ≠ k j) → atBit f x i=0
  guessP : ∀ i, i<n → prior (atBit f x (k i))=parent L D (midAt w i)
  guessM : ∀ i, i<n → target (atBit f x (k i))=parent L D (midAt w (S i))
  good : ∀ i, i<n → 16*t*width < scores i (parent L D (midAt w (S i)))
  sign : ∀ i, i<n →
    let q := atBit f x (k i)
    actual q (bit x (k i)) =
      tested (scores i) (16*t*width) (nextWord L Y V h w i (sampled q))

variable {scores : N M → Fn M}
theorem interval_win (a : Interval L Y V n h B w D)
    (g : Tape L Y V n h w width t D x f k scores) (u : Inside f)
    (d : Inside track) (init : track 0 = parent L D (midAt w 0))
    (link : ∀ i, i<n → track (S i) = nextWord L Y V h w i (track i))
    (many : quota≤tally (trackCount f k track x) n) :
    Prediction.Win (watch wager f) (watch predict f) quota x := by
  apply win u g.slots g.spaced _ g.outside
  · have e := follows a d init link
    rw [←tally_eq] at many ⊢
    have h : Inside (fun j => if trackCount f k track x j then (1:N M) else 0) := by
      let j := Num.norm (IU823FO.V.root M)
      let s := (FnV.fixed g.slots).call j
      let q := (FnV.fixed u).call (cylD (RV.const x) s)
      refine graph_exists (Num.cond ?_ (Num.const _) (Num.const _))
      let l := q.hi.hi.hi.hi.lo
      let r := q.hi.hi.hi.hi.hi
      let b := q.hi.hi.hi.lo
      let c := Num.cond ((bitD (RV.const x) s).eq (Num.const (1:N M))) l r
      let z := (FnV.fixed d).call j
      exact (z.eq (Num.const _)).or ((q.lo.eq z).and
        (((b.eq (Num.const _)).and (c.eq (Num.const _))).or
        ((((Num.const _).lt l).and (l.le b)).iff (((Num.const _).lt r).and (r.le b))).neg))
    have q : Inside (fun j => if paid f k x j then (1:N M) else 0) :=
      graph_exists (Num.cond (paidD u g.slots x (Num.norm (IU823FO.V.root M))) (Num.const _) (Num.const _))
    apply ll many
    apply sum_sub h q
    intro i l
    simp only [trackCount,paid,e i (le_of_lt l),g.guessP i l]
    exact refl _
  intro i l
  dsimp only
  rw [g.guessP i l,g.guessM i l]
  refine ⟨ltS.mpr (zle _),ltS.mpr (zle _),?_⟩
  intro m
  have y := g.sign i l
  dsimp only at y
  rw [m,nextWord,midpoint a.spaced a.entries a.listed a.order a.pruned a.last a.safe l,
    tested,ite_eq_left (g.good i l)] at y
  exact y

end Signs
end MartinLR.Transfer

