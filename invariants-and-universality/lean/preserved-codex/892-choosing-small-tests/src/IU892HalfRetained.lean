import IU892LotteryRange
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

theorem rate_arith {j q : N B} (e : BelowHalf q.v j.v) : plus j j < q := by
  obtain ⟨⟨t,o,h,k,p⟩,_⟩ := e
  obtain rfl := uniq_one Z hw k
  have y : Binary (S (1 : N B)).v := ⟨_,_,zero_empty Z hw,canonicalSucc Z w _,canonicalSucc Z w _⟩
  obtain rfl := BaireCat.same_binary Z h y
  have g := (rat_cmp Z hw (S 1) q 1 j).mp p
  rwa [time_succ,times_one,times_one] at g

include hm hc in
theorem half_retained {n p j q : N B} (j0 : 0 < j) (rate : BelowHalf q.v j.v)
    (hb : Binary b) (hT : PowerOf T k b) (hF : PowerOf F T q.v)
    (g : MapTo f n.v F) (inj : InjectiveOn f) (onto : ∀ x, x ∈ₘ F → ∃ i, Get f i x)
    (hR : Graph R n.v) (r : ∀ i l a, Get f i l → Get R i a → Unary a l z c ∧ BorelSet a c w)
    (ret : Retained U R mu j.v) (cp : CardAs p.v U) :
    n ≤ plus p p := by
  have su : Sub U n.v := by
    intro i u
    obtain ⟨_,l,_⟩ := (ret i).mp u
    exact hR.domain l
  obtain ⟨Y,dy⟩ := Z.diff n.v U
  have sy : Sub Y n.v := fun i u => ((dy _).mp u).1
  obtain ⟨l,lw,lc⟩ := Avoid.card_subset Z hw n.ok sy
  let m : N B := ⟨l,lw⟩
  obtain ⟨dis,u⟩ := dy.pieces su
  have eq := cards_eq Z hw (cards_add Z hw p m cp lc dis u) (card_identity Z _)
  obtain ⟨A,a,bor,ext⟩ := extend_rows Z (w:=w) (c:=c) hR (by
    intro i b e
    obtain ⟨s,t⟩ := g.total (hR.domain e)
    exact (r i s b t e).2)
  obtain ⟨b',h',c'⟩ := hc
  obtain rfl := BaireCat.same_binary Z h' hb
  have half : plus m m ≤ n := by
    refine half_markov Z hw ⟨b',h',c'⟩ hm j0 (rate_arith Z hw rate) a bor sy lc ?_ ?_
    · intro i b iy t
      by_contra bad
      refine ((dy _).mp iy).2 ((ret _).mpr ⟨b,ext i b (sy _ iy) t,fun o h => ?_⟩)
      obtain rfl := uniq_one Z hw h
      exact bad
    intro y yc
    obtain ⟨K,read,t⟩ := fixed_coin_count Z hw hF g inj onto hR c' hT
      (z:=z) (fun i p e h l => (r _ _ _ h l).1) yc
    exact ⟨K,fun i b iy x l => read i b (ext i b (sy _ iy) x) l,t⟩
  rw [← eq] at half ⊢
  apply IU823FO.monoR
  refine (IU823FO.total _ _).resolve_right fun lt => IU823FO.nlt half ?_
  rw [IU823FO.comm p m]
  exact IU823FO.strictR _ lt

#check half_retained
#print axioms half_retained
end IU892Transfer
