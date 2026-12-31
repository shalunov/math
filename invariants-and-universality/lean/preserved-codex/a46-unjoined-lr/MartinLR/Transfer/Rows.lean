import MartinLR.Transfer.Second
import RR.ModelDescent

/-! The suffix bit order is the ordinal sum of the ordinary bit orders
of the rows. The least row at which two arrays differ is selected inside
the model, including when earlier rows form a limit segment. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes



namespace BitOrder
variable {o : BitOrder M} {i j k : N M} {a b x y z t : Real M}

def rowBit (o : BitOrder M) (i j : N M) :=
  o.lt (lo i) (lo j) ∨ (lo i = lo j ∧ hi i < hi j)

def rows (o : BitOrder M) : BitOrder M where
  lt := o.rowBit
  definable := fun i j => (o.definable i.lo j.lo).or ((i.lo.eq j.lo).and (i.hi.lt j.hi))
  ir := fun i => fun h => h.elim (o.ir _) (fun h => IU823FO.ir _ h.2)
  trans := by
    rintro i j k (u|⟨u,l⟩) (v|⟨v,t⟩)
    · exact .inl (o.trans u v)
    · exact .inl (v ▸ u)
    · exact .inl (u.symm ▸ v)
    exact .inr ⟨u.trans v,IU823FO.trans l t⟩
  linear := by
    intro i j
    rcases o.linear (lo i) (lo j) with h|h|h
    · rcases total (hi i) (hi j) with (v|v)|v
      · exact .inl ((full_pair i).symm.trans (((congrArg (fun a => cp a (hi i)) h).trans (congrArg (cp (lo j)) v)).trans (full_pair j)))
      · exact .inr (.inl (.inr ⟨h,v⟩))
      exact .inr (.inr (.inr ⟨h.symm,v⟩))
    · exact .inr (.inl (.inl h))
    exact .inr (.inr (.inl h))
  least := by
    rintro P d ⟨i,f⟩
    let Q := fun r => ∃ k, P (cp r k)
    have u : LocalPred M Q := by
      intro Γ A I r
      apply D.exN
      exact d (r.up.cp (Num.norm (V.last _)))
    obtain ⟨r,g,v⟩ := o.least (P:=Q) u ⟨lo i,hi i,by rw [full_pair]; exact f⟩
    obtain ⟨k,p,l⟩ := Machine.least (P:=fun k => P (cp r k))
      (d ((Num.const _).cp (Num.norm (V.root _)))) g
    refine ⟨cp r k,p,?_⟩
    intro m w b
    have e : P (cp (lo m) (hi m)) := by rw [full_pair]; exact b
    simp only [rowBit,lo_cp,hi_cp] at w
    rcases w with w|⟨w,z⟩
    · exact v _ w ⟨_,e⟩
    rw [w] at e
    exact l _ z e

def Before (x y : Real M) : Prop := ∃ k, Agree x y k ∧ bit x k = 0 ∧ bit y k = 1
def Same (o : BitOrder M) (i : N M) (x y : Real M) :=
  ∀ j, o.lt j i → lane j x = lane j y

theorem earlier_iff : o.rows.Earlier x y ↔
    ∃ i, o.Same i x y ∧ Before (lane i x) (lane i y) := by
  constructor
  · rintro ⟨k,p,u,v⟩
    refine ⟨lo k,fun j h => Real.by_bit fun n => ?_,hi k,fun n h => ?_,?_,?_⟩
    · rw [lane_bit,lane_bit]
      apply p; exact .inl (by rw [lo_cp]; exact h)
    · rw [lane_bit,lane_bit]
      apply p; exact .inr (by simp only [lo_cp,hi_cp]; exact ⟨trivial,h⟩)
    · rwa [lane_bit,full_pair]
    rwa [lane_bit,full_pair]
  rintro ⟨i,s,k,p,u,v⟩
  rw [lane_bit] at u v
  refine ⟨cp i k,fun n l => ?_,u,v⟩
  change o.rowBit n (cp i k) at l
  simp only [rowBit,lo_cp,hi_cp] at l
  have e : bit (lane (lo n) x) (hi n) = bit (lane (lo n) y) (hi n) := by
    rcases l with h|⟨rfl,h⟩
    · rw [s _ h]
    exact p _ h
  rwa [lane_bit,lane_bit,full_pair] at e

theorem differing (o : BitOrder M) (e : x ≠ y) :
    ∃ i, o.Same i x y ∧ lane i x ≠ lane i y := by
  let P := fun i => ∃ j, bit x (cp i j) ≠ bit y (cp i j)
  have d : LocalPred M P := by
    intro Γ A I i
    apply D.exN
    let w := i.up.cp (Num.norm (V.last A))
    exact ((bitD (RV.const _) w).eq (bitD (RV.const _) w)).neg
  have a : ∃ i, P i := by
    apply Classical.byContradiction
    intro no
    apply e
    apply Real.by_bit
    intro j
    apply not_not.mp
    intro h
    exact no ⟨lo j,hi j,by rwa [full_pair]⟩
  obtain ⟨i,⟨k,p⟩,l⟩ := o.least (P:=P) d a
  refine ⟨i,fun j h => Real.by_bit fun n => ?_,fun v => p ?_⟩
  · rw [lane_bit,lane_bit]
    exact not_not.mp fun w => l _ h ⟨n,w⟩
  rw [← lane_bit,← lane_bit,v]

theorem same_through (u : o.Same i x y)
    (locality : ∀ j, o.lt j i → o.Same j z t → lane j x = lane j y → lane j z = lane j t) :
    o.Same i z t := by
  intro j h
  apply Classical.byContradiction
  intro bad
  have n : z ≠ t := fun e => bad (congrArg _ e)
  obtain ⟨k,p,l⟩ := o.differing n
  apply l
  have v : o.lt k i := by
    rcases o.linear k j with rfl|v|v
    · exact h
    · exact o.trans v h
    exact (bad (p j v)).elim
  exact locality k v p (u _ v)

theorem unique_rows (o : BitOrder M)
    (locality : ∀ i, o.Same i z t → lane i z = lane i t) : z = t := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i,u,v⟩ := o.differing h
  exact v (locality _ u)

/-- Local comparisons use only earlier output rows, regardless of
the chronological order in which the assignments were made. -/
theorem increasing (u : o.rows.Earlier x y)
    (locality : ∀ i, o.Same i z t → lane i x = lane i y → lane i z = lane i t)
    (rise : ∀ i, o.Same i z t → Before (lane i x) (lane i y) → Before (lane i z) (lane i t)) :
    o.rows.Earlier z t := by
  obtain ⟨i,h,g⟩ := earlier_iff.mp u
  have s := same_through h (z:=z) (t:=t) (fun j _ => locality j)
  exact earlier_iff.mpr ⟨i,s,rise _ s g⟩

end BitOrder
end MartinLR.Transfer
