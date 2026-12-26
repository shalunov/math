import IU892ExpandMap
import IU892ExpandSep
import IU892EdgesFree
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S)
open IU821FO (pow pow_pos)
universe u
variable {X : Type u} [L.Structure X] {w mu c k d f x y a : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

structure Distribution (mu c k d f : X) : Prop where
  domain : Sub d k
  gd : GD d c w
  positive : ¬ NullBorel mu d c w
  free : EdgeFree d mu k w
  graph : MapTo f d c
  inj : InjectiveOn f
  readout : ∀ x y, Get f x y → ∃ r, Accum mu k w x r ∧ UnitCut r w ∧
    Get r (0 : N B).v (1 : N B).v ∧ bits Z hw y = expand (M:=B) r

include hc hm in
theorem distribution_exists (ad : AD w) (ck : Closed k c w) (pos : ¬ NullBorel mu k c w)
    (atom : NoPointMass mu k c w) :
    ∃ d e f, DiffSet d k e ∧ NullBorel mu e c w ∧ Distribution Z hw mu c k d f := by
  obtain ⟨t,l,H,F,gt,dt,nl,pt,hH,hF,acc,str,_⟩ := cut_map Z hw hc hm ad ck pos atom
  have tk : Sub t k := fun _ h => ((dt _).mp h).1
  obtain ⟨d,r,gd,dd,nr,pd,free,nonzero⟩ := edge_free Z hw hc hm ck atom gt tk pt
  have ds : Sub d t := fun _ h => ((dd _).mp h).1
  have dk := BM.sub_trans ds tk
  obtain ⟨e,he⟩ := Z.join l r
  obtain ⟨f,hf,read⟩ := expand_map Z hw hc hF d
  have iscut {x u} (g : Get F x u) : UnitCut u w := (hH _).mp (hF.range g)
  refine ⟨d,e,f,?_,null_join Z hw hm nl nr he,dk,gd,pd,free,hf,?_,?_⟩
  · intro x
    rw [dd x,dt x,he x]
    exact ⟨fun h => ⟨h.1.1,fun v => v.elim h.1.2 h.2⟩,
      fun h => ⟨⟨h.1,fun v => h.2 (.inl v)⟩,fun v => h.2 (.inr v)⟩⟩
  · have irr {x y z} (gx : Get f x z) (gy : Get f y z) (lt : Before w x y) : False := by
      have xd := hf.1.domain gx
      have yd := hf.1.domain gy
      obtain ⟨u,gu⟩ := hF.total (dk _ xd)
      obtain ⟨v,gv⟩ := hF.total (dk _ yd)
      exact expand_sep Z hw (iscut gu) (iscut gv) (nonzero _ _ xd (acc _ _ gu))
        (nonzero _ _ yd (acc _ _ gv)) (str _ _ _ _ (ds _ xd) gu gv lt).2
        ((read _ _ _ gx gu).symm.trans (read _ _ _ gy gv))
    intro x y z gx gy
    have sub := BM.sub_trans dk ck.1
    exact ((before_cases Z hw hc (sub _ (hf.1.domain gx)) (sub _ (hf.1.domain gy))).resolve_left
      (irr gx gy)).resolve_right (irr gy gx)
  intro x y g
  have xd := hf.1.domain g
  obtain ⟨u,gu⟩ := hF.total (dk _ xd)
  exact ⟨u,acc _ _ gu,iscut gu,nonzero _ _ xd (acc _ _ gu),read _ _ _ g gu⟩

#check distribution_exists
#print axioms distribution_exists
end IU892Transfer
