import IU892TailFamilies
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

def Credit (mu a w o p q : X) : Prop :=
  ∃ k l, k ∈ₘ w ∧ Succ l k ∧ ¬ PositiveAt mu a k p ∧ ¬ RatLess o q l p

theorem creditD {α : Type*} (mu a w o p q : α) :
    D fun v : α → X => Credit (v mu) (v a) (v w) (v o) (v p) (v q) := by
  unfold Credit
  apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.Succ
  apply D.conj; apply D.neg; apply D.PositiveAt; apply D.neg; apply D.RatLess

theorem credit_read (p q : N B) :
    Credit mu a w (1 : N B).v p.v q.v ↔
      ∃ k : N B, ¬ PositiveAt mu a k.v p.v ∧ times (S k) q ≤ p := by
  constructor
  · rintro ⟨k,l,kw,e,f,h⟩
    let i : N B := ⟨k,kw⟩
    have t : l = (S i).v := Z.ext fun x => (e x).trans (canonicalSucc Z w k x).symm
    subst l
    refine ⟨i,f,(IU823FO.split_lt _ _).resolve_left fun lt => h ((rat_cmp Z hw 1 q (S i) p).mpr ?_)⟩
    rw [times_one]
    exact lt
  rintro ⟨k,d,e⟩
  refine ⟨k.v,(S k).v,k.ok,canonicalSucc Z w _,d,fun l => ?_⟩
  have u := (rat_cmp Z hw 1 q (S k) p).mp l
  rw [times_one] at u
  exact IU823FO.nlt e u

include hm in
theorem credit_next (i q : N B) (ha : BorelSet a c w) (hb : BorelSet b c w)
    (j : JoinSet v a b) (r : Credit mu a w (1 : N B).v (pow i).v q.v)
    (u : Budget mu b (pow (S i)).v) :
    Credit mu v w (1 : N B).v (pow (S i)).v q.v := by
  obtain ⟨k,d,e⟩ := (credit_read Z hw _ _).mp r
  have sc := mt (pos_scale Z hw hm (a:=a) k (pow i) (S 1) (pow_pos i)
    (IU823FO.ltS.mpr (IU823FO.zle _))).mp d
  have t (n : N B) : times n (S 1) = plus n n := by
    rw [times_flip,times_comm n 1,times_one]
  have db : pow (S i) = plus (pow i) (pow i) := IU821FO.stretch_s _ _
  rw [t,t,← db] at sc
  obtain ⟨l,hl⟩ := Z.diff b a
  have add : JoinSet v a l := by
    classical
    intro x; rw [j x,hl x]
    exact ⟨fun p => if h : x ∈ₘ a then .inl h else .inr ⟨p.resolve_left h,h⟩,
      fun p => p.imp_right And.left⟩
  have lt := sum_bound Z hw hm ha (hb.relative_diff Z ha hl)
    (fun x xa xl => ((hl _).mp xl).2 xa) add (plus k k) 1 (pow (S i)) sc
    (fun p => u _ (one_spec Z hw) (hm.mono Z hw (hb.relative_diff Z ha hl) hb
      (fun x hx => ((hl x).mp hx).1) p))
  refine (credit_read Z hw _ _).mpr ⟨_,lt,?_⟩
  rw [plus_one Z hw,← IU823FO.ps,← IU823FO.sp,times_plus,db]
  exact IU821FO.sum_mono e e

#print axioms credit_next
end IU892Transfer
