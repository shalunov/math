import Directed.Spin
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

/-- Answer the scheduled question from the two already decoded
prefixes, with the original interleaving of the three tapes. -/
def answer (π : Fn M) (B : Real M) (h j : N M) :=
  let n := lo j
  let m := half n
  if phase n = 0 then bit B m else
    if phase m = 0 then question π (earlierLabel h) (half m)
    else question π (earlierInput h) (half m)

def triple (π : Fn M) (B : Real M) (r x : Fn M) : Seed M :=
  ⟨B,name π r,name π x⟩

theorem ev_l (B T : Real M) (n : N M) : bit (join B T) (ev n) = bit B n := (join_spec B T n).1
theorem ev_r (B T : Real M) (n : N M) : bit (join B T) (S (ev n)) = bit T n := (join_spec B T n).2

theorem answer_ask (e : Effective π) (a : Inside r₀) (b : Inside x₀)
    (B : Real M) (l : j ≤ k) :
    answer π B (past r₀ x₀ k) j = ask (triple π B r₀ x₀) j := by
  have t : lo j ≤ k := ll (lo_le _) l
  rw [ask,ite_eq_left (lo_le _)]
  change answer _ _ _ _ = bit (join B (join (name π r₀) (name π x₀))) (lo j)
  simp only [answer]
  rcases parity (lo j) with ⟨n,d|d⟩
  · rw [d,phase,half,div_even,hi_cp,lo_cp,ite_eq_left rfl,ev_l]
  rw [d] at t
  have y : n < k := tll (ltS.mpr (leP n n)) t
  rw [d,phase,half,div_odd,hi_cp,lo_cp,ite_eq_right nz,ev_r]
  rcases parity n with ⟨m,g|g⟩
  · rw [g] at y
    have w : m < k := llt (leP _ _) y
    rw [g,phase,half,div_even,hi_cp,lo_cp,ite_eq_left rfl,ev_l,
      name_bit e a,earlier_label_bit a b w]
  rw [g] at y
  have w : m < k := llt (ll (leP _ _) (.inr (next _))) y
  rw [g,phase,half,div_odd,hi_cp,lo_cp,ite_eq_right nz,ev_r,
    name_bit e b,earlier_input_bit a b w]

theorem scheduled (e : Effective π) (a : Inside r₀) (b : Inside x₀)
    (B : Real M) (j b₀ l : N M) :
    answer π B (past r₀ x₀ (cell (cp j b₀) l)) j = ask (triple π B r₀ x₀) j :=
  answer_ask e a b B (ll (cpL _ _) (ll (cpL _ _) (cpL _ _)))

/-- All reads of a digit code are computable from a varying table. -/
theorem questionParamPC {g : N M → Fn M} (v : Computes o π)
    (a : ∀ {f : Fn M}, Computes o f → Computes o (fun i => g i (f i))) (b : Computes o f) :
    Computes o (fun n => question π (g n) (f n)) := by
  let r := b.left.left
  let p := b.left.right
  let h := a r.left
  let d := r.left.right.ifz h (((compDiv o).ap h).left)
  let z := v.ap (r.pair (a ((r.pair p.left).pair (kon 0))))
  exact b.right.ifz ((Check.le r.right (kon 1)).choose
    ((Check.eq z p.right).choose (kon 1) (kon 0))
    ((Check.eq d p).choose (kon 1) (kon 0))) (((compDiv o).ap (a b)).right)

theorem answerPC (e : Effective π) (c : TLe B X) (h : Computes (bit X) a) (j : Computes (bit X) b) :
    Computes (bit X) (fun i => answer π B (a i) (b i)) := by
  let u := (compDiv (bit X)).ap j.left
  let v := (compDiv (bit X)).ap u.left
  exact u.right.ifz (Computes.ap c u.left)
    (v.right.ifz
      (questionParamPC (g:=fun i => earlierLabel (a i)) (e _) (fun f => (h.look f).left) v.left)
      (questionParamPC (g:=fun i => earlierInput (a i)) (e _) (fun f => (h.look f).right) v.left))

theorem turnAtPC (e : Effective π) (k : Computes o a) (h : Computes o b) (i : Computes o c)
    (x : Computes o f) : Computes o (fun n => turnAt π (a n) (b n) (c n) (f n)) :=
  k.right.ifz x (twistPC x ((Check.eq k.left i).choose
    (questionParamPC (g:=fun i => earlierLabel (b i)) (e _) (fun f => (h.look f).left) (k.right.cut (kon 1)))
    (kon 0)))

end Product

end Directed
