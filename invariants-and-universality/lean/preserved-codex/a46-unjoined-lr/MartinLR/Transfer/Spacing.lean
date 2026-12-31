import MartinLR.Transfer.Counting
import RR.ModelThreshold
import RR.ModelCount

/-! The offset check for one proposed entry and one terminal word.
Instead of locating the first divergence, compare the two middles
directly. Scales separated by two exponents have disjoint bad windows. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting
namespace Spacing
variable {L : Fn M} {i j k n m a r c b e t h w : N M} {x y : Real M}
variable {P : N M → Prop} {F : N M → N M → Prop}
open RR.Internal.Listing (tally_union)
open RR.Internal.Listing.Lottery (tallyD)

def sumEvent (F : N M → N M → Prop) (m w : N M) :=
  ∃ i, i < m ∧ F i w

theorem sumEventD {U W : Γ → N M} (d : SeqDef M F) (u : Num A U) (w : Num A W) :
    D A (fun a => sumEvent F (U a) (W a)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  exact (i.lt u.up).and (d i w.up)

theorem union (d : SeqDef M F) (b : ∀ i, i < m → tally (F i) n ≤ t) :
    tally (sumEvent F m) n ≤ m*t := by
  apply D.ind (r:=fun i => i ≤ m → tally (sumEvent F i) n ≤ i*t) _ _ _ m (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp
      ((tallyD (P:=fun z => sumEvent F (asN M z))
        (sumEventD d i.up (Num.norm (V.last _))) (Num.const _)).le (timesD i (Num.const _)))
  · intro _
    have eq : tally (sumEvent F 0) n = 0 :=
      (tally_card (P:=sumEvent F 0) (fun w => sumEventD d (Num.const _) w) n).eq
        (Card.zero (fun _ h => by obtain ⟨⟨i,l,_⟩,_⟩ := h; exact lt0 _ l))
    rw [eq]; exact zle _
  intro i v l
  have s (m) : LocalPred M (sumEvent F m) := fun w => sumEventD d (Num.const _) w
  have q : LocalPred M (F i) := fun w => d (Num.const _) w
  have y := v (le_of_lt (Sle.mp l))
  rw [←mul_eq,times_comm,times_s,times_comm t]
  apply ll (tally_union (s i) q (s (S i)) _) (sum_mono y (b i (Sle.mp l)))
  rintro _ _ ⟨k,g,f⟩
  rcases ltS.mp g with rfl|g
  · exact .inr f
  exact .inl ⟨k,g,f⟩

/-- Trial j is numbered from one. c is the actual offset, and u is
the exponent with Δ/2 = 2^u. We charge all pairs, so no checking of the
allowed offset or scale range is needed for the upper bound. -/
def Offends (L : Fn M) (x y : Real M) (j a w : N M) :=
  let q := pow (lo w)
  w = cp (lo w) (hi w) ∧ a = hi w + j * (q+q) ∧
  ∃ p b, p + (q+q+q) = a ∧ b + q = a ∧ Agree x y (L p) ∧ ¬Agree x y (L b)

theorem offendsD {X Y : Γ → Real M} {J K W : Γ → N M}
    (l : Inside L) (dx : RV A X) (dy : RV A Y) (j : Num A J) (a : Num A K) (w : Num A W) :
    D A (fun z => Offends L (X z) (Y z) (J z) (K z) (W z)) := by
  let q := stretchD (Num.const (1:N M)) w.lo
  apply (w.eq (w.lo.cp w.hi)).and
  apply (a.eq (w.hi.add (timesD j (q.add q)))).and
  apply D.exN
  apply D.exN
  let b := Num.norm (V.last A.up)
  let p := (Num.norm (V.last A)).up
  exact ((p.add ((q.add q).add q).up.up).eq a.up.up).and (((b.add q.up.up).eq a.up.up).and
    ((agreeD dx.up.up dy.up.up ((FnV.fixed l).call p)).and
      (agreeD dx.up.up dy.up.up ((FnV.fixed l).call b)).neg))

theorem inject {v : N M} (f : Offends L x y j a w) (g : Offends L x y j a v)
    (h : lo w = lo v) : w = v := by
  obtain ⟨u,b,_⟩ := f
  obtain ⟨r,d,_⟩ := g
  rw [h] at b u
  have z : hi w = hi v := by grind
  exact (u.trans (by rw [z])).trans r.symm

theorem scale_close {v : N M} (l : ∀ i j, i ≤ j → L i ≤ L j)
    (f : Offends L x y j a w) (g : Offends L x y j a v) :
    lo v ≤ S (lo w) := by
  apply (total _ _).resolve_right
  intro far
  obtain ⟨_,_,p,_,e,_,m,_⟩ := f
  obtain ⟨_,_,_,b,_,u,_,q⟩ := g
  have big := RR.Internal.Radius.pow_mono (Sle.mpr far)
  have twice (n : N M) : pow (S n) = plus (pow n) (pow n) := stretch_s _ _
  rw [twice,twice] at big
  simp only [plus_eq] at big
  have z := zle (pow (lo w))
  have k : b ≤ p := by grind
  exact q (m.mono (l _ _ k))

theorem pair_price (d : LocalPred M P)
    (same : ∀ w v, P w → P v → lo w = lo v → w = v)
    (close : ∀ w v, P w → P v → lo v ≤ S (lo w)) (n : N M) :
    tally P n ≤ 2 := by
  let E := fun i => ∃ w, P w ∧ lo w = i
  have q : LocalPred M E := by
    intro Γ A I k
    apply D.exN
    let w := Num.norm (V.last A)
    exact (d w).and (w.lo.eq k.up)
  by_cases h : ∃ i, E i
  · obtain ⟨i,⟨w,p,e⟩,k⟩ := Machine.least (P:=E) (q (Num.norm (V.root M))) h
    have r (v) (u : P v) : v = w ∨ lo v = S (lo w) := by
      have b := close w v p u
      rcases b with b|b
      · exact .inr b
      have f : i ≤ lo v := (total _ _).resolve_right (fun l => k _ l ⟨v,u,rfl⟩)
      rw [← e] at f
      exact .inl (same _ _ u p (anti (ltS.mp b) f))
    by_cases b : ∃ v, P v ∧ v ≠ w
    · obtain ⟨v,y,u⟩ := b
      have t : Card (fun z => z=w ∨ z=v) (S 1) :=
        (Card.one (P:=fun z => z=w) (a:=w) (fun _ => Iff.rfl)).insert
          (x:=v) u (fun _ => Iff.rfl)
      apply (tally_card d n).subset t
      rintro z ⟨l,_⟩
      exact (r z l).imp_right fun g => same _ _ l y (g.trans ((r v y).resolve_left u).symm)
    have t : Card (fun z => z=w) 1 := Card.one (a:=w) (fun _ => Iff.rfl)
    exact ll ((tally_card d n).subset t (fun z l => not_not.mp (fun v => b ⟨z,l.1,v⟩)))
      (le_of_lt (next _))
  have e : tally P n = 0 := (tally_card d n).eq (Card.zero (fun w g => h ⟨_,w,g.1,rfl⟩))
  rw [e]; exact zle _

theorem at_most_two (d : Inside L) (l : ∀ i j, i ≤ j → L i ≤ L j)
    (x y : Real M) (j a n : N M) : tally (Offends L x y j a) n ≤ 2 :=
  pair_price (P:=Offends L x y j a)
    (fun w => offendsD d (RV.const _) (RV.const _) (Num.const _) (Num.const _) w)
    (fun _ _ f g => inject f g) (fun _ _ f g => scale_close l f g) n

end Spacing
end MartinLR.Transfer

