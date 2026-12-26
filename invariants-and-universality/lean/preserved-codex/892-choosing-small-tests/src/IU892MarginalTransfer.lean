import IU892ListedCylinders
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S)
open IU821FO (pow pow_pos Cyl)
universe u
variable {X : Type u} [L.Structure X] {w mu c k d f x y a b l : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

include hc hm in
theorem listed_bound (ck : Closed k c w) (atom : NoPointMass mu k c w) (fine : Fine mu k w)
    (H : Distribution Z hw mu c k d f) (u : X) (n m : N B) :
    ∃ a, Part Z hw f d a n (Listed Z hw u m) ∧ ¬ PositiveAt mu a m.v (pow n).v := by
  obtain ⟨g,hg,ev⟩ := listed_graph Z hw H.graph u n
  obtain ⟨a,t⟩ := hg.2.1 _ m.ok
  refine ⟨a,ev m a t,?_⟩
  let R (v : Env X) := ∀ p, Get (v (param g)) (v arg) p →
    ¬ PositiveAt (v (param mu)) p (v arg) (v (param (pow n).v))
  have hR : D R := by
    unfold R
    apply D.all; apply D.imp; apply D.Get; apply D.neg; apply D.PositiveAt
  refine hw.induct Z R hR ?_ ?_ _ m.ok a t
  · intro e h
    obtain rfl := Z.uniqEmpty h (zero_empty Z hw)
    intro p gp
    have part := ev 0 p gp
    have ep : EmptySet p := by
      intro x xp
      obtain ⟨y,xy⟩ := H.graph.total (part.1 x xp)
      obtain ⟨i,lt,_⟩ := (part.2 _ _ xy).mp xp
      exact IU823FO.lt0 i lt
    exact null_avoid hm (empty_closed_null Z hw hc hm ep).2
  intro i j iw s ih
  let r : N B := ⟨i,iw⟩
  obtain rfl := BM.succ_eq Z s (canonicalSucc Z w i)
  obtain ⟨b,q⟩ := hg.2.1 _ iw
  intro p e
  exact listed_step Z hw hc hm ck atom fine H (ev r b q) (ev (S r) p e) (ih _ q)

include hc hm in
theorem distribution_marginal (ck : Closed k c w) (atom : NoPointMass mu k c w) (fine : Fine mu k w)
    (H : Distribution Z hw mu c k d f) : MarginalBound Z hw mu f c := by
  rintro n m P ⟨u,_,list⟩ _ a b region pre j pos
  obtain ⟨t,part,ht⟩ := listed_bound Z hw hc hm ck atom fine H u n m
  have eq : b = t := by
    apply Z.ext
    intro x
    by_cases xd : x ∈ₘ d
    · obtain ⟨y,g⟩ := H.graph.total xd
      exact (pre.eval H.graph g).trans (((region _).trans (and_iff_right (H.graph.range g))).trans
        ((list _).trans (part.2 x y g).symm))
    exact iff_of_false (fun xb => xd (pre.sub H.graph.1 x xb)) (fun xt => xd (part.1 x xt))
  obtain rfl := eq
  refine (IU823FO.split_lt _ _).resolve_right fun r => ht (pos_le Z hw hm (pow_pos n) ?_ pos)
  rw [times_pow m j,times_one]
  exact r

#check distribution_marginal
#print axioms distribution_marginal
end IU892Transfer
