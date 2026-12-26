import IU892Markov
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
variable {M : Model.{u}} {p q n a b : N M}

theorem miss_count (e : plus a b = n) (h : times p n < times a (S p)) :
    times b (S p) ≤ n := by
  rw [times_flip] at h
  have r := h
  rw [← e,times_comm p,times_plus] at r
  have s := (split_lt (times b p) a).resolve_right fun k => nlt (monoR _ k) r
  rw [times_flip,← e]
  exact monoL _ (.inr s)

theorem hit_count (e : plus a b = n) (h : times b q < n) (r : p < q) :
    times p n < times a q := by
  have u := times_le n (Sle.mpr r)
  rw [time_succ,times_comm q,← e,times_plus] at u
  rw [e] at u
  refine (split_lt _ _).resolve_right fun k => ?_
  exact nlt u (llt (monoL _ k) (strictR _ h))
end

theorem count_split {n : N B} (h : Graph s n.v) (x : X) :
    ∃ a b, ∃ r t : N B, Accepting a s x ∧ DiffSet b n.v a ∧ CardAs r.v a ∧ CardAs t.v b ∧
      plus r t = n := by
  obtain ⟨a,p⟩ := Z.cut n.v (fun e => ∃ E, Get (e (param s)) (e arg) E ∧ e (param x) ∈ₘ E)
    (by apply D.ex; apply D.conj; apply D.Get; apply D.atom)
  have l : Sub a n.v := fun i e => ((p i).mp e).1
  have m : Accepting a s x :=
    fun i => (p i).trans ⟨And.right,fun e => ⟨by obtain ⟨_,g,_⟩ := e; exact h.domain g,e⟩⟩
  obtain ⟨b,q⟩ := Z.diff n.v a
  obtain ⟨r,rw,ra⟩ := Avoid.card_subset Z hw n.ok l
  obtain ⟨t,tw,tb⟩ := Avoid.card_subset Z hw n.ok (a:=b) (fun _ e => ((q _).mp e).1)
  obtain ⟨d,j⟩ := q.pieces l
  exact ⟨a,b,⟨r,rw⟩,⟨t,tw⟩,m,q,ra,tb,cards_eq Z hw
    (cards_add Z hw ⟨r,rw⟩ ⟨t,tw⟩ ra tb d j) (card_identity Z _)⟩

theorem misses_above {p n : N B} (h : Graph s n.v) (u : Above s x p.v (S p).v w) :
    ∃ b, (∀ i a, Get s i a → ¬ x ∈ₘ a → i ∈ₘ b) ∧
      ∃ t : N B, CardAs t.v b ∧ times t (S p) ≤ n := by
  obtain ⟨a,b,r,t,m,q,ca,cb,e⟩ := count_split Z hw h x
  obtain ⟨a',r',n',g,l,j,k,v⟩ := u
  obtain rfl := g.dom_eq Z h
  obtain rfl := Z.ext fun i => (l i).trans (m i).symm
  have v' := (rat_cmp Z hw p (S p) ⟨r',j⟩ n).mp v
  rw [cards_eq Z hw (i:=⟨r',j⟩) k ca] at v'
  refine ⟨b,?_,t,cb,miss_count e v'⟩
  intro i E f y
  refine (q _).mpr ⟨h.domain f,fun ia => ?_⟩
  obtain ⟨E',f',m'⟩ := (m _).mp ia
  exact y (h.2.2 _ _ _ f' f ▸ m')

#print axioms misses_above
end IU892Transfer
