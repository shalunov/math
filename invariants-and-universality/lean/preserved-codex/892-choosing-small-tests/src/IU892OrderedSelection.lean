import IU892MeasureMerge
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

include Z hw hc hm ad in
theorem measure_select_step (hp : Prefix P m c w) (sm : Succ m n) (last : Get P n mu)
    (prev : SelectAt P n c w) : SelectAt P m c w := by
  intro A hA lim
  obtain ⟨J,hJ,inj⟩ := bijection Z hw
  obtain ⟨W,hW,ev⟩ := powers Z hw
  obtain ⟨H,hH⟩ := Z.maps n c
  obtain ⟨F,hF,code⟩ := measure_family Z mu n c H hW hJ inj hA
  obtain ⟨G,K,hG,hK,sel⟩ := measure_choices Z hw hc hm ad hp sm last hJ hA hH
    hW ev hF code lim prev
  obtain ⟨g,mg⟩ := merge Z hJ hG (by
    intro i g hg
    obtain ⟨_,p⟩ := hF.2.1 i (hG.domain hg)
    obtain ⟨_,q⟩ := hK.2.1 i (hG.domain hg)
    exact (sel _ _ _ _ p hg q).1.1)
  obtain ⟨h,mh⟩ := merge Z hJ hK (by
    intro i h hh
    obtain ⟨_,p⟩ := hF.2.1 i (hK.domain hh)
    obtain ⟨_,q⟩ := hG.2.1 i (hK.domain hh)
    exact (sel _ _ _ _ p q hh).1.2.1)
  obtain ⟨L,hL,large,events⟩ := events Z hH hF hG hK sel
  obtain ⟨b,hb,hall⟩ := ordered_before Z hw ad hc hp sm L hL large
  obtain ⟨D',hd⟩ := Z.maps m c
  obtain ⟨T,hT⟩ := Z.cut D' (fun e => ChosenAt (e (param A)) (e (param g)) (e (param h))
    (e arg) (e (param w))) (by apply D.ChosenAt)
  have endread (r : X) (e : MapTo r m c) : r ∈ₘ T ↔ ChosenAt A g h r w :=
    (hT r).trans ⟨And.right,fun t => ⟨(hd r).mpr e,t⟩⟩
  have nw := hw.closed Z hp.1 _ (BM.succ_hit sm)
  obtain ⟨v,y⟩ := Z.lastStep P T n c w
  refine ⟨g,h,merged_picks Z hJ hA hF hG hK code sel mg mh,T,
    (large_succ Z hw nw sm y).mpr (large_mono Z hw nw hb ?_),endread⟩
  intro x hx xb
  apply (y x hx).mpr
  apply measure_union_step Z hw hm last sm endread
  intro i
  obtain ⟨V,p⟩ := hF.2.1 _ i.ok
  obtain ⟨g',u⟩ := hG.2.1 _ i.ok
  obtain ⟨h',t⟩ := hK.2.1 _ i.ok
  obtain ⟨a,l⟩ := hL.2.1 _ i.ok
  have hit := ((events _ _ _ _ _ l p u t x).mp (hall x hx xb _ a l)).2
  obtain ⟨_,R,d,e,s,q⟩ := code _ _ p
  obtain rfl := hW.2.2 _ _ _ e (ev i)
  exact local_cheap Z hJ hA i.ok s q mg mh u t hit

/-- Printed selection rule for every internally finite ordered prefix,
including the empty prefix and every alternation of the two tags. -/
theorem ordered_selection (Z : ZF X) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hp : Prefix P n c w) : SelectAt P n c w := by
  refine hw.induct Z (fun e => ∀ P, Prefix P (e arg) (e (param c)) (e (param w)) →
    SelectAt P (e arg) (e (param c)) (e (param w)))
    (by apply D.all; apply D.imp; apply D.Prefix; apply D.SelectAt) ?_ ?_ n hp.1 P hp
  · exact fun i e P _ => empty_select Z hw ad e P c
  intro i j iw s ih P h
  obtain ⟨Q,q,_,r⟩ := CategoryPrefix.restrict Z h iw (BM.succ_le s)
  have prev := CategoryPrefix.select_same r (ih Q q)
  obtain ⟨tag,last⟩ := h.2.1.2.1 i (BM.succ_hit s)
  rcases h.2.2 i tag last with z|t
  · exact mixed_category_step Z hw ad hc h s last z prev
  exact measure_select_step Z hw hc t ad h s last prev

#check ordered_selection
#print axioms measure_select_step
#print axioms ordered_selection
end IU892Transfer
