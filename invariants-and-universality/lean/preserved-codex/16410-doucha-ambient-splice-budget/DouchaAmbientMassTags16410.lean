import DouchaAmbientMassArith16410

/-! Explicit tags and actual model bijections for rebracketing finite
unions. These lemmas do not assume arithmetic on external naturals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

private def Nest (M : ZFCModel.{0}) (x a b z : M.obj) : Prop :=
  ∃ y, y = M.ordered b z ∧ x = M.ordered a y

private theorem dNest (M : ZFCModel.{0}) (x a b z : Nat) :
    M.D (fun e => Nest M (e x) (e a) (e b) (e z)) := by
  unfold Nest
  sets16410

private theorem nestIff {x a b z : M.obj} : Nest M x a b z ↔ x = M.ordered a (M.ordered b z) :=
  ⟨fun ⟨_,eq,h⟩ => eq ▸ h,fun h => ⟨_,rfl,h⟩⟩

private def Reassoc (M : ZFCModel.{0}) (a b x y : M.obj) : Prop :=
  (∃ z, Nest M x a a z ∧ y = M.ordered a z) ∨
  (∃ z, Nest M x a b z ∧ Nest M y b a z) ∨
  (∃ z, x = M.ordered b z ∧ Nest M y b b z)

private theorem dReassoc (M : ZFCModel.{0}) (a b x y : Nat) :
    M.D (fun e => Reassoc M (e a) (e b) (e x) (e y)) := by
  unfold Reassoc
  exact ((dNest M (x+1) (a+1) (a+1) 0).both (D.orderedEq M (y+1) (a+1) 0)).some.either
    (((dNest M (x+1) (a+1) (b+1) 0).both (dNest M (y+1) (b+1) (a+1) 0)).some.either
      (((D.orderedEq M (x+1) (b+1) 0).both (dNest M (y+1) (b+1) (b+1) 0)).some))

private theorem reassoc_uniq_left {x x' y : M.obj}
    (r : Reassoc M M.empty M.one x y) (s : Reassoc M M.empty M.one x' y) : x = x' := by
  rcases r with ⟨a,h,r⟩ | ⟨a,h,r⟩ | ⟨a,h,r⟩ <;>
  rcases s with ⟨b,k,s⟩ | ⟨b,k,s⟩ | ⟨b,k,s⟩
  · exact (nestIff.mp h).trans ((ordered_inj (r.symm.trans s)).2 ▸ nestIff.mp k).symm
  · exact (M.succ_ne _ (ordered_inj (r.symm.trans (nestIff.mp s))).1.symm).elim
  · exact (M.succ_ne _ (ordered_inj (r.symm.trans (nestIff.mp s))).1.symm).elim
  · exact (M.succ_ne _ (ordered_inj ((nestIff.mp r).symm.trans s)).1).elim
  · have e := (ordered_inj (ordered_inj ((nestIff.mp r).symm.trans (nestIff.mp s))).2).2
    exact (nestIff.mp h).trans (e ▸ nestIff.mp k).symm
  · exact (M.succ_ne _ (ordered_inj (ordered_inj ((nestIff.mp r).symm.trans (nestIff.mp s))).2).1.symm).elim
  · exact (M.succ_ne _ (ordered_inj ((nestIff.mp r).symm.trans s)).1).elim
  · exact (M.succ_ne _ (ordered_inj (ordered_inj ((nestIff.mp r).symm.trans (nestIff.mp s))).2).1).elim
  · have e := (ordered_inj (ordered_inj ((nestIff.mp r).symm.trans (nestIff.mp s))).2).2
    exact h.trans (e ▸ k).symm

private theorem reassoc_uniq_right {x y y' : M.obj}
    (r : Reassoc M M.empty M.one x y) (s : Reassoc M M.empty M.one x y') : y = y' := by
  rcases r with ⟨a,r,h⟩ | ⟨a,r,h⟩ | ⟨a,r,h⟩ <;>
  rcases s with ⟨b,s,k⟩ | ⟨b,s,k⟩ | ⟨b,s,k⟩
  · have e := (ordered_inj (ordered_inj ((nestIff.mp r).symm.trans (nestIff.mp s))).2).2
    exact h.trans (e ▸ k).symm
  · exact (M.succ_ne _ (ordered_inj (ordered_inj ((nestIff.mp r).symm.trans (nestIff.mp s))).2).1.symm).elim
  · exact (M.succ_ne _ (ordered_inj ((nestIff.mp r).symm.trans s)).1.symm).elim
  · exact (M.succ_ne _ (ordered_inj (ordered_inj ((nestIff.mp r).symm.trans (nestIff.mp s))).2).1).elim
  · have e := (ordered_inj (ordered_inj ((nestIff.mp r).symm.trans (nestIff.mp s))).2).2
    exact (nestIff.mp h).trans (e ▸ nestIff.mp k).symm
  · exact (M.succ_ne _ (ordered_inj ((nestIff.mp r).symm.trans s)).1.symm).elim
  · exact (M.succ_ne _ (ordered_inj (r.symm.trans (nestIff.mp s))).1).elim
  · exact (M.succ_ne _ (ordered_inj (r.symm.trans (nestIff.mp s))).1).elim
  · exact (nestIff.mp h).trans ((ordered_inj (r.symm.trans s)).2 ▸ nestIff.mp k).symm

theorem tagged_reassociate {A B C AB BC P Q : M.obj}
    (a : Tagged M A B AB) (b : Tagged M B C BC) (p : Tagged M AB C P) (q : Tagged M A BC Q) :
    M.Equinum P Q := by
  let env := push M.empty (M.env M.one)
  obtain ⟨r,hr⟩ := M.relate P Q env (fun e => Reassoc M (e 2) (e 3) (e 0) (e 1)) (dReassoc M 5 6 0 1)
  obtain ⟨s,hs⟩ := M.relate Q P env (fun e => Reassoc M (e 2) (e 3) (e 1) (e 0)) (dReassoc M 5 6 1 0)
  change M.Rel P Q r (Reassoc M M.empty M.one) at hr
  change M.Rel Q P s (fun y x => Reassoc M M.empty M.one x y) at hs
  refine antisymm (disjoint_codes hr ?_ (fun _ _ _ _ _ _ => reassoc_uniq_left))
    (disjoint_codes hs ?_ (fun _ _ _ _ _ _ => reassoc_uniq_right))
  · intro x xP
    rcases (p x).mp xP with ⟨u,uAB,rfl⟩ | ⟨u,uC,rfl⟩
    · rcases (a u).mp uAB with ⟨v,vA,rfl⟩ | ⟨v,vB,rfl⟩
      · exact ⟨_,(q _).mpr (.inl ⟨v,vA,rfl⟩),.inl ⟨v,nestIff.mpr rfl,rfl⟩⟩
      · exact ⟨_,(q _).mpr (.inr ⟨_,(b _).mpr (.inl ⟨v,vB,rfl⟩),rfl⟩),
          .inr (.inl ⟨v,nestIff.mpr rfl,nestIff.mpr rfl⟩)⟩
    · exact ⟨_,(q _).mpr (.inr ⟨_,(b _).mpr (.inr ⟨u,uC,rfl⟩),rfl⟩),
        .inr (.inr ⟨u,rfl,nestIff.mpr rfl⟩)⟩
  · intro y yQ
    rcases (q y).mp yQ with ⟨u,uA,rfl⟩ | ⟨u,uBC,rfl⟩
    · exact ⟨_,(p _).mpr (.inl ⟨_,(a _).mpr (.inl ⟨u,uA,rfl⟩),rfl⟩),.inl ⟨u,nestIff.mpr rfl,rfl⟩⟩
    · rcases (b u).mp uBC with ⟨v,vB,rfl⟩ | ⟨v,vC,rfl⟩
      · exact ⟨_,(p _).mpr (.inl ⟨_,(a _).mpr (.inr ⟨v,vB,rfl⟩),rfl⟩),
          .inr (.inl ⟨v,nestIff.mpr rfl,nestIff.mpr rfl⟩)⟩
      · exact ⟨_,(p _).mpr (.inr ⟨v,vC,rfl⟩),.inr (.inr ⟨v,rfl,nestIff.mpr rfl⟩)⟩

theorem tagged_interchange {A B C D AB CD AC BD P Q : M.obj}
    (fA : FiniteSet M A) (fB : FiniteSet M B) (fC : FiniteSet M C) (fD : FiniteSet M D)
    (ab : Tagged M A B AB) (cd : Tagged M C D CD) (ac : Tagged M A C AC) (bd : Tagged M B D BD)
    (p : Tagged M AB CD P) (q : Tagged M AC BD Q) : M.Equinum P Q := by
  obtain ⟨bc,fbc,hbc⟩ := finite_tagged_sum fB fC
  obtain ⟨cb,fcb,hcb⟩ := finite_tagged_sum fC fB
  have fcd : FiniteSet M CD := by
    obtain ⟨v,fv,hv⟩ := finite_tagged_sum fC fD
    exact finite_mass_transfer (tagged_equinum cd hv (token_equinum_refl _) (token_equinum_refl _)) fv
  have fbd : FiniteSet M BD := by
    obtain ⟨v,fv,hv⟩ := finite_tagged_sum fB fD
    exact finite_mass_transfer (tagged_equinum bd hv (token_equinum_refl _) (token_equinum_refl _)) fv
  obtain ⟨rest,fr,hr⟩ := finite_tagged_sum fB fcd
  obtain ⟨rest',_,hr'⟩ := finite_tagged_sum fbc fD
  obtain ⟨rest'',_,hr''⟩ := finite_tagged_sum fcb fD
  obtain ⟨end',fe,he⟩ := finite_tagged_sum fC fbd
  obtain ⟨start,_,hs⟩ := finite_tagged_sum fA fr
  obtain ⟨endSet,_,hk⟩ := finite_tagged_sum fA fe
  have switch := equinum_transitive (token_equinum_symm (tagged_reassociate hbc cd hr' hr))
    (equinum_transitive (tagged_equinum hr' hr'' (tagged_swap_card hbc hcb) (token_equinum_refl _))
      (tagged_reassociate hcb bd hr'' he))
  exact equinum_transitive (tagged_reassociate ab hr p hs)
    (equinum_transitive (tagged_equinum hs hk (token_equinum_refl _) switch)
      (token_equinum_symm (tagged_reassociate ac he q hk)))

end IU16410.DouchaMixed
