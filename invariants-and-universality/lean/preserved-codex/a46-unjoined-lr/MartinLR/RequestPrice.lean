import MartinLR.Requests
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K : Real M} {i j k l n m d w v : N M}

namespace Requests
open Blocks Listing.Lottery

def Line (U : Real M) (j i : N M) := TrueTag U i ∧ row i = j
def LineEvent (U : Real M) (j i : N M) (x : Real M) := Line U j i ∧ Cylinder i x

variable (h : LocalPred M (TrueTag U))
include h

theorem lineD (j : N M) : LocalPred M (Line U j) :=
  fun t => (h t).and (t.hi.lo.eq (Num.const _))

theorem lineEventD (j : N M) : ChoiceDef M (LineEvent U j) :=
  fun t x => (lineD h j t).and (inCylD x t.hi.hi)

theorem lineAdd (j i n : N M) (l : i ≤ n) :
    size (Any (LineEvent U j) (S i)) n =
      plus (size (Any (LineEvent U j) i) n) (size (LineEvent U j i) n) := by
  have p : ChoiceDef M (LineEvent U j) := lineEventD h j
  apply size_add (anyR p _) (fun x => p (Num.const _) x)
  · rintro _ _ a ⟨k,b,d,c⟩
    exact ⟨k,b,d,cylL (ll (length_le _) (ll (.inr b) l)) _ _ a c⟩
  · rintro x ⟨k,b,⟨p,e⟩,c⟩ ⟨⟨q,f⟩,d⟩
    exact ne_of_lt b (disjoint p q (e.trans f.symm) c d)
  exact anyS _ _

theorem line_balance (j n : N M) :
    stretch (price (Line U j) n n) (S (S 0)) =
      stretch (size (Any (LineEvent U j) n) n) (rebate j) := by
  have p : LocalPred M (Line U j) := lineD h j
  apply D.ind (r:=fun i => i ≤ n →
    stretch (price (Line U j) i n) (S (S 0)) =
      stretch (size (Any (LineEvent U j) i) n) (rebate j)) _ _ _ n (refl _)
  · let t := Num.norm (IU823FO.V.root M)
    exact (t.le (Num.const _)).imp ((stretchD (priceD p t _) (Num.const _)).eq
      (stretchD (anyNum (lineEventD h j) t _) (Num.const _)))
  · intro _;rw [price0 p,anyZero,zero_stretch,zero_stretch]
  intro i g l
  have t := le_of_lt (Sle.mp l)
  rw [priceS p,lineAdd h j i n t,stretch_add,stretch_add,g t,Blocks.rate]
  by_cases e : Line U j i
  · have b := balance e.1.1 t
    rw [e.2] at b
    rw [ite_eq_left e,←b,size_ext (P:=LineEvent U j i) (Q:=Cylinder i)
      (fun _ => ⟨fun a => a.2,fun a => ⟨e,a⟩⟩)]
  rw [ite_eq_right e,size_none (P:=LineEvent U j i) (fun _ g => e g.1),zero_stretch,zero_stretch]

theorem line_price (b : Budget U) (j n k : N M) (g : plus (rebate j) (S k) = S j) :
    stretch (price (Line U j) n n) (S (S (S k))) ≤ pow n := by
  have q := size_mono (anyR (lineEventD h j) n) (stageR U j n) n (by
    rintro x ⟨i,v,⟨p,e⟩,c⟩
    have a := (true_at p c).1
    rw [e] at a
    exact stage_mono (ll (length_le _) (.inr v)) _ a)
  rw [show S (S (S k)) = plus (S (S 0)) (S k) by rw [sp,sp,zp],
    stretch_assoc,line_balance h,←stretch_assoc,g]
  exact ll (stretch_mono _ q) (b _ _)

def Before (U : Real M) (j i : N M) := TrueTag U i ∧ row i < j

theorem beforeD (j : N M) : LocalPred M (Before U j) :=
  fun a => (h a).and (a.hi.lo.lt (Num.const _))

theorem beforeStep (n j : N M) :
    price (Before U (S j)) n n = plus (price (Before U j) n n) (price (Line U j) n n) := by
  unfold price
  have a := rateIn (beforeD h j) n
  have b := rateIn (lineD h j) n
  rw [←sigma_add a b]
  apply sigma_eq (rateIn (beforeD h _) n) (inside_add a b)
  intro i _
  unfold Blocks.rate Before Line
  rw [ltS]
  by_cases q : TrueTag U i
  · rcases total (row i) j with (r|r)|r
    · simp only [q,r,ir,true_and,refl j,ite_false,ite_true,zp]
    · simp only [q,r,ne_of_lt r,true_and,ite_false,ite_true,le_of_lt r,p0]
    have v := nlt (le_of_lt r)
    simp only [q,v,(ne_of_lt r).symm,true_and,ite_false,show ¬row i ≤ j from fun h => nlt h r,p0]
  simp only [q,false_and,ite_false,p0]

theorem beforeNum {y : Γ → N M} (p : Num C y) (n : N M) :
    Num C (fun z => price (Before U (ev (y z))) n n) := by
  apply sigmaD (F:=fun z => Blocks.rate (Before U (ev (y z))) n) (Num.const _)
  let t := Num.norm (IU823FO.V.last C)
  let P := fun z : Γ × M.obj => TrueTag U (asN M z.2) ∧ row (asN M z.2) < ev (y z.1)
  have g : D C.up P := (h t).and (t.hi.lo.lt (p.up.add p.up))
  unfold FnV
  have key : (fun x : Γ × M.obj => Blocks.rate (Before U (ev (y x.1))) n (asN M x.2)) =
      (fun x => if P x then pow (cut n (lo (asN M x.2))) else 0) := by
    funext x
    by_cases z : P x
    · exact (ite_eq_left (show Before U (ev (y x.1)) (asN M x.2) from z)).trans (ite_eq_left z).symm
    exact (ite_eq_right (show ¬Before U (ev (y x.1)) (asN M x.2) from z)).trans (ite_eq_right z).symm
  rw [key]
  exact Num.cond g (stretchD (Num.const 1) ((Num.const n).cut t.lo)) (Num.const 0)

theorem beforeZero (n : N M) : price (Before U 0) n n = 0 := by
  apply D.ind (r:=fun i => price (Before U 0) i n = 0) _
    (price0 (beforeD h 0) _) _ n
  · exact (priceD (beforeD h _) (Num.norm (IU823FO.V.root M)) _).eq (Num.const _)
  intro i a
  rw [priceS (beforeD h _),a,zp,Blocks.rate,ite_eq_right (fun t => lt0 _ t.2)]

theorem pair_price (b : Budget U) (n i : N M) :
    stretch (plus (price (Line U (ev i)) n n) (price (Line U (S (ev i))) n n))
      (S (S i)) ≤ pow n := by
  have a := line_price h b (ev i) n i (by rw [rebate_even,ps];rfl)
  have z := line_price h b (S (ev i)) n i (by rw [rebate_odd,ps,sp];rfl)
  apply cancel_stretch (n:=1)
  rw [show (1 : N M) = S 0 from rfl,stretch_s _ 0,stretch_s _ 0,stretch_zero,stretch_zero,
    stretch_add,←add_swap]
  rw [stretch_s _ (S (S i))] at a z
  exact sum_mono a z

theorem request_price (b : Budget U) (n : N M) :
    stretch (price (TrueTag U) n n) 1 ≤ pow n := by
  have inv (i : N M) :
      plus (stretch (price (Before U (ev i)) n n) (S i)) (pow n) ≤ stretch (pow n) i := by
    apply D.ind (r:=fun j =>
      plus (stretch (price (Before U (ev j)) n n) (S j)) (pow n) ≤ stretch (pow n) j) _ _ _ i
    · let a := Num.norm (IU823FO.V.root M)
      exact ((stretchD (beforeNum h a _) a.s).add (Num.const _)).le
        (stretchD (Num.const _) a)
    · rw [ev0,beforeZero h,zero_stretch,zp,stretch_zero];exact refl _
    intro j g
    rw [evS,beforeStep h,beforeStep h,add_assoc,stretch_add,stretch_s (pow n)]
    apply ll (monoL _ (monoR _ (pair_price h b n j)))
    rw [stretch_s,add_assoc,←add_swap]
    exact sum_mono g g
  have e : price (TrueTag U) n n = price (Before U (ev n)) n n := by
    apply sigma_eq (rateIn h _) (rateIn (beforeD h _) _)
    intro i v
    have t : row i < ev n := tll (llt (row_le i) v) (leP _ _)
    simp only [Blocks.rate,Before,t,and_true]
  rw [e]
  apply cancel_stretch (n:=n)
  rw [←stretch_assoc,show plus (1 : N M) n = S n by rw [comm,show (1:N M)=S 0 from rfl,ps,p0]]
  exact ll (leP _ _) (inv n)

end Requests
end MartinLR
