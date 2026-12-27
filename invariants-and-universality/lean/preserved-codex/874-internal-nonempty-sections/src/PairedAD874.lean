import TurnPlay874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

theorem paired_ad (z : ZF B.toSets) (ad : IU874.AD B.toSets) : IU823FO.AD B := by
  intro W _
  obtain ⟨P,t,r⟩ := alternate_payoff (B:=B) z W
  obtain ⟨i,H,s,b,hH,hs,win⟩ := ad P t
  rcases turn_bit z b with rfl|rfl
  · refine .inl ⟨reply true s,reply_in true s,?_⟩
    intro p q hp hq k
    rw [← r _ _ hp hq]
    have e := follows_turn z true hp hq hs hH (fun j => by
      change weave p q (ev j) = _
      rw [weave_even]
      simpa only [clockKey,ite_true] using k j)
    exact (win _ (graph_map z (weave_in hp hq).graph) e).trans (iff_of_true rfl trivial)
  · refine .inr ⟨reply false s,reply_in false s,?_⟩
    intro p q hp hq k
    rw [← r _ _ hp hq]
    have e := follows_turn z false hp hq hs hH (fun j => by
      change weave p q (S (ev j)) = _
      rw [weave_odd]
      simpa only [clockKey,Bool.false_eq_true,ite_false] using k j)
    exact (win _ (graph_map z (weave_in hp hq).graph) e).trans (iff_of_false (z.succ_ne _) id)

theorem paired_native {M : Sets.{u}} (z : ZF M) (ad : IU874.AD M) :
    IU823FO.AD (carrier z) := paired_ad (B:=carrier z) z ad

#print axioms paired_ad
#print axioms paired_native
end IU874.Link
