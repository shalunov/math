import MartinLR.Transfer.TrueLists
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Chunks
variable {I U' V' L' H' B' : Γ → N M} {R' : Γ → Real M} {b₀ u₀ r₀ : N M}

variable (H : Catalogue w) (u' : TLe (join w X) Y) (a' : TLe A₀ Y) (y : C.o=IU823FO.bit Y)

theorem namesD (k c q l z : N M) (T : Real M) : Spacing.Entries (names J O k c q l z T) :=
  Words.entries (wordsD J O _ _ _ _ _ _ _)

theorem validD (k c q l z : N M) (T : Real M) : SeqDef M (valid J O k c q l z T) :=
  Words.presentD (length_in J O _ _ _ _ _ _) (wordsD J O _ _ _ _ _ _ _)

theorem ranks (a : Selected J (J.observer H u' a' y) D T k c x t j l z) :
    ∀ i n, tally (P J (J.observer H u' a' y) k c (lo x) l z T i) n ≤ rows c (lo x) :=
  fun _ n => list_cap J H u' a' y a.1.1 a.1.2.2.1 (chunk_pos _ _ _) _ n T

theorem pruned (a : Selected J (J.observer H u' a' y) D T k c x t j l z) :
    let O := J.observer H u' a' y
    Spacing.Pruned (L J O k c (lo x) l z)
      (names J O k c (lo x) l z T) (valid J O k c (lo x) l z T) (rows c (lo x)) := by
  intro O
  exact Words.pruned (wordsD J O _ _ _ _ _ _ _)
    (monotone J O (ordered J H u' a' y k) a) (ranks J H u' a' y a)

theorem listed (a : Selected J (J.observer H u' a' y) D T k c x t j l z) (i : N M) :
    let O := J.observer H u' a' y
    Spacing.Listed (L J O k c (lo x) l z)
      (names J O k c (lo x) l z T) (valid J O k c (lo x) l z T) D (rows c (lo x)) i := by
  intro O
  have m := ordered J H u' a' y k
  exact Words.listed (wordsD J O _ _ _ _ _ _ _) (monotone J O m a) (ranks J H u' a' y a)
    (fun i _ => genuine J O m a i)

theorem interval (a : Selected J (J.observer H u' a' y) D T k c x t j l z)
    (b : Spacing.Spaced w' n (offset c (lo x)))
    (g : ¬Spacing.Ambiguous (L J (J.observer H u' a' y) k c (lo x) l z)
      (names J (J.observer H u' a' y) k c (lo x) l z T) (fan c (lo x)) (rows c (lo x)) n w') :
    let O := J.observer H u' a' y
    Signs.Interval (L J O k c (lo x) l z)
      (names J O k c (lo x) l z T) (valid J O k c (lo x) l z T)
      n (rows c (lo x)) (offset c (lo x)) w' D := by
  intro O
  refine ⟨monotone J O (ordered J H u' a' y _) a,length_in J O _ _ _ _ _ _,
    namesD J O _ _ _ _ _ _,validD J O _ _ _ _ _ _,pruned J H u' a' y a,
    listed J H u' a' y a _,b,?_⟩
  rw [arity] at g
  simp only [←Counting.mul_eq,Limit.mul_bridge]
  exact g

end Chunks
end Visits
end MartinLR.Transfer
