import IU892FiniteSamples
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

/-- For an incidence matrix, sum the row bound or the column bound,
using only internal finite induction and Cartesian products. -/
def Below (rev : Bool) (n p i j : X) : Prop :=
  if rev then ¬ RatLess n j p i else ¬ RatLess p i n j

theorem belowD {α : Type*} (rev : Bool) (n p i j : α) :
    D fun e : α → X => Below rev (e n) (e p) (e i) (e j) := by
  cases rev <;> simp only [Below, Bool.false_eq_true, ite_false, ite_true] <;>
    apply D.neg <;> apply D.RatLess

def Cmp {M : IU823FO.Model.{u}} (rev : Bool) (a b : N M) : Prop :=
  if rev then b ≤ a else a ≤ b

theorem below_read (rev : Bool) (n p i j : N B) :
    Below rev n.v p.v i.v j.v ↔ Cmp rev (times n i) (times p j) := by
  have e (a b : N B) : (¬ b < a) ↔ a ≤ b :=
    ⟨fun h => (IU823FO.total _ _).resolve_right h,IU823FO.nlt⟩
  cases rev <;> simp only [Below,Cmp,Bool.false_eq_true,ite_false,ite_true,rat_cmp Z hw,e]

theorem count_fold (rev : Bool) (i j : N B) (hF : Graph F T) (sep : SeparatedRows F)
    (row : ∀ x a, Get F x a → ∃ p : N B, CardAs p.v a ∧ Cmp rev i (times p j))
    {n : N B} (card : CardAs n.v U) (sub : Sub U T) (un : SeqUnion V F U) :
    ∃ p : N B, CardAs p.v V ∧ Cmp rev (times n i) (times p j) := by
  suffices ∀ k, k ∈ₘ w → ∀ s b, CardAs k s → Sub s T → SeqUnion b F s →
      ∃ p, p ∈ₘ w ∧ CardAs p b ∧ Below rev k p i.v j.v by
    obtain ⟨p,pw,q,l⟩ := this _ n.ok U V card sub un
    exact ⟨⟨p,pw⟩,q,(below_read Z hw rev n ⟨p,pw⟩ i j).mp l⟩
  refine hw.induct Z (fun e => ∀ s b, CardAs (e arg) s → Sub s (e (param T)) →
    SeqUnion b (e (param F)) s → ∃ p, p ∈ₘ e (param w) ∧ CardAs p b ∧
    Below rev (e arg) p (e (param i.v)) (e (param j.v)))
    (by apply D.all; apply D.all; apply D.imp; apply D.CardAs; apply D.imp; apply D.sub
        apply D.imp; apply D.SeqUnion; apply D.ex; apply D.conj; apply D.atom; apply D.conj
        apply D.CardAs; apply belowD) ?_ ?_
  · intro k ek s b h _ e
    obtain rfl := Z.uniqEmpty ek (zero_empty Z hw)
    refine ⟨_,(0 : N B).ok,empty_card ek (collect_empty e (card_empty ek h)),
      (below_read Z hw rev 0 0 i j).mpr ?_⟩
    rw [time_zero,time_zero]
    cases rev <;> exact IU823FO.refl _
  intro m l mw sl ih A t hA hsub ht
  let k : N B := ⟨m,mw⟩
  obtain rfl := BM.succ_eq Z sl (canonicalSucc Z w m)
  obtain ⟨L,x,cx,xl,r⟩ := card_peel Z sl hA
  have st : Sub L T := fun _ h => hsub _ ((r _).mpr (.inl h))
  obtain ⟨u,bu⟩ := collect_subset Z hF st
  obtain ⟨a,e⟩ := hF.2.1 x (hsub _ ((r _).mpr (.inr rfl)))
  obtain ⟨ds,h⟩ := collect_append hF sep r xl bu ht e
  obtain ⟨p,pw,cp,bp⟩ := ih L u cx st bu
  let v : N B := ⟨p,pw⟩
  have l := (below_read Z hw rev k v i j).mp bp
  obtain ⟨q,cq,bq⟩ := row _ _ e
  refine ⟨_,(plus v q).ok,cards_add Z hw v q cp cq ds h,
    (below_read Z hw rev (S k) (plus v q) i j).mpr ?_⟩
  rw [time_succ,times_plus]
  cases rev <;> exact IU821FO.sum_mono l bq

#print axioms count_fold
end IU892Transfer
