import MartinLR.Transfer.ChunkBudget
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

namespace Words
variable {P : N M → N M → Prop} {L : Fn M} {s h : N M}

def AtRank (P : N M → N M → Prop) (i s w : N M) :=
  P i w ∧ tally (P i) w = s

def entry (P : N M → N M → Prop) (i s : N M) :=
  sample (minim (AtRank P i s))

def Present (L : Fn M) (P : N M → N M → Prop) (i s : N M) :=
  (∃ w, AtRank P i s w) ∧ ∀ j, j≤i → P j (Cyl (entry P i s) (L j))

theorem atD (d : SeqDef M P) (i : Num A I) (s : Num A B') (w : Num A U') :
    IU823FO.D A (fun z => AtRank P (I z) (B' z) (U' z)) :=
  (d i w).and ((tallyD (P:=fun z => P (I z)) (d i.up (Num.norm (V.last _))) w).eq s)

theorem entries (d : SeqDef M P) : Spacing.Entries (entry P) :=
  fun i s => sampleD (minD (P:=fun _ => AtRank P _ _)
    (atD d i.up s.up (Num.norm (V.last _))))

theorem presentD (u : Inside L) (d : SeqDef M P) : SeqDef M (Present L P) := by
  intro Γ A I S i s
  let j := Num.norm (V.last A)
  apply IU823FO.D.and
  · apply IU823FO.D.exN
    exact atD d i.up s.up j
  apply IU823FO.D.allN
  exact (j.le i.up).imp (d j (cylD (entries d i.up s.up) ((FnV.fixed u).call j)))

theorem strict {P : N M → Prop} (d : LocalPred M P) (v : P i) (m : i<j) :
    tally P i<tally P j := by
  apply Sle.mp
  have a : S (tally P i)=tally P (S i) := by
    have p : Step (M:=M) (fun j z => if P j then S z else z) :=
      fun j z => Num.cond (d j) z.s z
    unfold tally
    rw [iter_succ _ p,ite_eq_left v]
  rw [a]
  exact (tally_card d _).subset (tally_card d _) (fun _ h => ⟨h.1,tll h.2 (Sle.mpr m)⟩)

theorem exact_word (d : SeqDef M P) (v : AtRank P i s w') :
    entry P i s = sample w' := by
  have p : LocalPred M (AtRank P i s) := fun w => atD d (Num.const _) (Num.const _) w
  have a := min_spec p ⟨_,v⟩
  have y : LocalPred M (P i) := fun w => d (Num.const _) w
  apply congrArg sample
  rcases total (minim (AtRank P i s)) w' with (e|e)|e
  · exact e
  · exact (ne_of_lt (strict y a.1.1 e) (a.1.2.trans v.2.symm)).elim
  exact (a.2 _ e v).elim

def Ready (L : Fn M) (P : N M → N M → Prop) (D : Real M) (i : N M) :=
  ∀ j, j≤i → P j (Cyl D (L j))

theorem listed (d : SeqDef M P) (o : ∀ i j, i≤j → L i≤L j)
    (b : ∀ i n, tally (P i) n≤h)
    (v : Ready L P D i) :
    Spacing.Listed L (entry P) (Present L P) D h i := by
  let w := Cyl D (L i)
  let s := tally (P i) w
  have r : AtRank P i s w := ⟨v i (refl _),rfl⟩
  have f : LocalPred M (P i) := fun w => d (Num.const _) w
  have e : Agree D (entry P i s) (L i) := by
    rw [exact_word d r]
    exact agreeCyl (sample_mem _)
  refine ⟨s,tll (strict f r.1 (IU823FO.next _)) (b _ _),⟨⟨w,r⟩,?_⟩,e⟩
  intro j l
  rw [←cyl_eq (e.mono (o _ _ l))]
  exact v _ l

theorem pruned (d : SeqDef M P) (o : ∀ i j, i≤j → L i≤L j)
    (b : ∀ i n, tally (P i) n≤h) :
    Spacing.Pruned L (entry P) (Present L P) h :=
  fun _ _ _ t _ l => listed d o b (fun _ g => t.2 _ (ll g l))

end Words
end Chunks
end Visits
end MartinLR.Transfer
