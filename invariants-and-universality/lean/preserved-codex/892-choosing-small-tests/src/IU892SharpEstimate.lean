import IU892OrderedSelection
import IU892DFirstInput
import IU892DSecondInput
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

section
open IU823FO
variable {M : Model.{u}} {j q r t p n s : N M}

theorem time_cancel {a b k : N M} (k0 : 0 < k)
    (h : times a k ≤ times b k) : a ≤ b :=
  (total _ _).resolve_right fun e => nlt h (times_lt k0 e)

theorem sharp_count (t0 : 0 < t) (j0 : 0 < j) (rate : plus j j < q)
    (size : s ≤ plus (times (plus t t) (plus j j)) (plus t t))
    (row : times r (times (plus t t) (plus j j)) ≤ times p j)
    (col : times p q ≤ times s n) : plus r r ≤ n := by
  let u := plus t t
  have a : s ≤ times u q := by
    have h := times_le u (Sle.mpr rate)
    rw [times_comm _ u,times_flip,times_comm q] at h
    exact ll size h
  have b := ll col (times_le n a)
  rw [times_rotate u q n] at b
  have q0 := tll (llt (zle _) rate) (refl _)
  have v := ll row (times_le j (time_cancel q0 b))
  rw [times_right,← times_plus,times_comm u n] at v
  change times r (times (plus u u) j) ≤ times (times n u) j at v
  rw [← times_assoc,times_right r] at v
  have e := time_cancel j0 (show times (times (plus r r) u) j ≤ times (times n u) j by
    rw [times_plus]
    exact v)
  exact time_cancel (tll t0 (leP _ _)) e
end

/- For a row of mass above 1/j, keep the actual number of tickets
at an arbitrary finer denominator. -/
include hc hm in
theorem ticket_lower {d j l : N B} (d0 : 0 < d)
    (hb : Binary b) (hT : PowerOf T n b) (nc : CardAs l.v T)
    (grid : Grid mu G H T c d.v w) (nw : n ∈ₘ w)
    (hF : Graph F w) (ba : BorelSet a c w)
    (cells : ∀ r v, Get G r v → Cell v r F n c (1 : N B).v)
    (hi : i ∈ₘ n) (h : Get F i a) (e : TicketRow s H T i (1 : N B).v)
    (heavy : PositiveAt mu a (1 : N B).v j.v) :
    ∃ p : N B, CardAs p.v s ∧ d ≤ times p j := by
  obtain ⟨u,g⟩ := Z.cut T (fun e => Get (e arg) (e (param i)) (e (param (1 : N B).v))) (by apply D.Get)
  change ∀ r, r ∈ₘ u ↔ r ∈ₘ T ∧ Get r i (1 : N B).v at g
  have su : Sub u T := fun _ t => ((g _).mp t).1
  obtain ⟨k,kw,cu⟩ := finite_subset Z hw l.ok nc su
  obtain ⟨a',ua⟩ := collect_subset Z grid.left su
  have subset : Sub a a' := by
    intro x xa
    obtain ⟨r,m,p⟩ := pattern_word Z hw hb nw hF x
    obtain ⟨v,y⟩ := grid.left.2.1 r ((hT _).mpr m)
    exact (ua _).mpr ⟨r,v,(g _).mpr ⟨(hT _).mpr m,(p _ _ hi h).mp xa⟩,y,
      (cells _ _ y x).mpr ⟨ba.1 _ xa,p⟩⟩
  have us : SeqUnion s H u := by
    intro x
    rw [e x]
    exact ⟨fun ⟨r,v,q,t,l,m⟩ => ⟨r,v,(g _).mpr ⟨q,t⟩,l,m⟩,
      fun ⟨r,v,q,l,m⟩ => ⟨r,v,((g _).mp q).1,((g _).mp q).2,l,m⟩⟩
  have est := grid_estimate Z hw hc hm d0 grid kw cu su ua us
  obtain ⟨p,q,kp,cq,t,_⟩ := estimate_read Z hw (n:=⟨k,kw⟩) est
  refine ⟨q,cq,IU823FO.ll ?_ (times_le _ t)⟩
  apply (IU823FO.total _ _).resolve_right
  intro y
  exact kp.2.1 (pos_le Z hw hm d0 (by rw [times_one]; exact .inr y)
    (hm.mono Z hw ba est.1 subset heavy))

#print axioms sharp_count
#print axioms ticket_lower
end IU892Transfer
