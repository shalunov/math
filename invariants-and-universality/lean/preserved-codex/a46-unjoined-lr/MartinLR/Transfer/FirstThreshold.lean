import MartinLR.Transfer.MeshGate
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

namespace Threshold
variable {F : Γ → Fn M}

def accepts (h n : N M) (g : Fn M) (i : N M) :=
  i ≤ sigma (Mesh.count n h) g ∧ Mesh.Trial.Valid h n g i
def choose (h n : N M) (g : Fn M) := minim (accepts h n g)

theorem acceptsD (h n : N M) (u : FnV A F) (i : Num A I) :
    IU823FO.D A (fun z => accepts h n (F z) (I z)) := by
  let t := Mesh.count n h
  let x := u.up.call (Num.norm (V.last A))
  let b := tallyD (P:=fun z j => F z j=0) (x.eq (Num.const _)) (Num.const t)
  let a := tallyD (P:=fun z => Block.portion (F z) (I z))
    (((Num.const _).lt x).and (x.le i.up)) (Num.const t)
  let p := i.eq (Num.const 0)
  let q := (Num.const t).lt (timesD (Num.const 2) b)
  let r := ((Num.const t).le (timesD (Num.const 4) a)).and
    ((timesD (Num.const 2) a).le (Num.const t))
  apply IU823FO.D.and (i.le (sigmaD (Num.const _) u))
  apply ((p.imp q).and (p.neg.imp r)).congr
  intro z
  unfold Mesh.Trial.Valid
  by_cases e : I z=0
  · simp only [e,ite_true,not_true_eq_false,true_implies,false_implies,and_true]
    rfl
  simp only [e,ite_false,not_false_eq_true,true_implies,false_implies,true_and]
  rfl

theorem chooseD (h n : N M) (u : FnV A F) : Num A (fun z => choose h n (F z)) :=
  minD (P:=fun z => accepts h n (F z)) (acceptsD h n u.up (Num.norm (V.last A)))

theorem fixed (u : Inside g) (v : sigma m g≤i) :
    Block.weight g m (sigma m g)=Block.weight g m i := by
  apply (tally_card (Block.portionD u _) _).eq
  have e : (fun r => Block.portion g (sigma m g) r ∧ r<m) =
      (fun r => Block.portion g i r ∧ r<m) := by
    funext r
    exact propext ⟨fun h => ⟨⟨h.1.1,ll h.1.2 v⟩,h.2⟩,
      fun h => ⟨⟨h.1.1,MartinLR.Weighted.summand u h.2⟩,h.2⟩⟩
  rw [e]
  exact tally_card (Block.portionD u _) _

theorem available (u : Inside g) (h n : N M)
    (atoms : ∀ j, 16*tally (fun r => g r=S j) (Mesh.count n h) ≤ Mesh.count n h) :
    ∃ i, accepts h n g i := by
  have ex : ∃ i, accepts h n g i := by
    obtain ⟨i,b⟩ := Mesh.Trial.choose u h n atoms
    rcases total i (sigma (Mesh.count n h) g) with l|l
    · exact ⟨i,l,b⟩
    have p : i ≠ 0 := Ne.symm (ne_of_lt (llt (zle _) l))
    rw [Mesh.Trial.Valid,ite_eq_right p,←fixed u (le_of_lt l)] at b
    have e : sigma (Mesh.count n h) g ≠ 0 := by
      intro z
      rw [z,Block.weight_zero u] at b
      have x := b.1
      simp only [show (4:N M)*0=0 by grind] at x
      exact nlt x (Mesh.count_pos _ _)
    exact ⟨_,refl _,by rw [Mesh.Trial.Valid,ite_eq_right e];exact b⟩
  exact ex

theorem valid (u : Inside g) (h n : N M)
    (atoms : ∀ j, 16*tally (fun r => g r=S j) (Mesh.count n h) ≤ Mesh.count n h) :
    Mesh.Trial.Valid h n g (choose h n g) := by
  have d : LocalPred M (accepts h n g) := fun i => acceptsD h n (FnV.fixed u) i
  exact (min_spec d (available u h n atoms)).1.2

theorem least (u : Inside g) (h n : N M)
    (atoms : ∀ j, 16*tally (fun r => g r=S j) (Mesh.count n h) ≤ Mesh.count n h)
    (e : Mesh.Trial.Valid h n g i) : choose h n g ≤ i := by
  have d : LocalPred M (accepts h n g) := fun i => acceptsD h n (FnV.fixed u) i
  rcases total i (sigma (Mesh.count n h) g) with l|l
  · have p : accepts h n g i := ⟨l,e⟩
    exact (total _ _).resolve_right (fun z => (min_spec d ⟨_,p⟩).2 _ z p)
  exact ll (min_spec d (available u h n atoms)).1.1 (le_of_lt l)

end Threshold
end Register
end MartinLR.Transfer

