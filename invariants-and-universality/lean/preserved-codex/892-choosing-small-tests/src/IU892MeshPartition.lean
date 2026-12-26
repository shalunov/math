import IU892MeshFold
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

structure Grid (mu F G T c d w : X) : Prop where
  left : Graph F T
  right : Graph G T
  sep : SeparatedRows F
  sep' : SeparatedRows G
  read : ∀ i a b, Get F i a → Get G i b →
    BorelSet a c w ∧ ∃ p, Ceiling mu a d p w ∧ CardAs p b

include hc hm in
theorem grid_estimate {d : N B} (d0 : 0 < d) (g : Grid mu F G T c d.v w)
    (nw : n ∈ₘ w) (cn : CardAs n U) (sub : Sub U T) (v : SeqUnion a F U) (q : SeqUnion b G U) :
    Estimate mu a b d.v c w n := by
  refine hw.induct Z (fun e => ∀ u x y, CardAs (e arg) u → Sub u (e (param T)) →
    SeqUnion x (e (param F)) u → SeqUnion y (e (param G)) u →
    Estimate (e (param mu)) x y (e (param d.v)) (e (param c)) (e (param w)) (e arg))
    (by apply D.all; apply D.all; apply D.all; apply D.imp; apply D.CardAs; apply D.imp; apply D.sub
        apply D.imp; apply D.SeqUnion; apply D.imp; apply D.SeqUnion; apply estimateD)
    ?_ ?_ n nw U a b cn sub v q
  · intro i ei u x y h _ e r
    obtain rfl := Z.uniqEmpty ei (zero_empty Z hw)
    have xt := (empty_closed_null Z hw hc hm (collect_empty e (card_empty ei h))).2
    refine estimate_intro Z hw 0 0 0 xt.1 ⟨(0 : N B).ok,null_avoid hm xt,fun k t =>
      (ei k t).elim⟩ (empty_card ei (collect_empty r (card_empty ei h))) (IU823FO.refl _) ?_
    exact IU823FO.zle _
  intro i j iw s ih A t z hA hsub ht hz
  let l : N B := ⟨i,iw⟩
  obtain rfl := BM.succ_eq Z s (canonicalSucc Z w i)
  obtain ⟨L,x,cx,xl,r⟩ := card_peel Z s hA
  have st : Sub L T := fun _ h => hsub _ ((r _).mpr (.inl h))
  obtain ⟨p,bp⟩ := collect_subset Z g.left st
  obtain ⟨u,bu⟩ := collect_subset Z g.right st
  obtain ⟨a,e⟩ := g.left.2.1 x (hsub _ ((r _).mpr (.inr rfl)))
  obtain ⟨b,e'⟩ := g.right.2.1 x (g.left.domain e)
  obtain ⟨ds,h⟩ := collect_append g.left g.sep r xl bp ht e
  obtain ⟨dt,h'⟩ := collect_append g.right g.sep' r xl bu hz e'
  obtain ⟨ba,n',q,k⟩ := g.read _ _ _ e e'
  exact estimate_step Z hw hm d0 (n:=l) (ih L p u cx st bp bu) ba ⟨n',q.1⟩ q k ds h dt h'

#print axioms grid_estimate
end IU892Transfer
