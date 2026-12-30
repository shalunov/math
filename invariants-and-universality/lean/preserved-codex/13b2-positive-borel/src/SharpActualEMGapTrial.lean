import SharpActualEMObservedEscape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 31000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y W Q D F T : V.obj} {H : V.obj → Prop}

/-- The one-cap obstruction. All trials are evaluated with the original
decoder. The last clause keeps the restrictions forced by the diagram. -/
def sharpEMGapTrial (G : SharpEMDecoder V) (A γ σ L Y v W Q T : V.obj) (H : V.obj → Prop) :=
  ∃ i c U X B p d a y, V.mem i Y ∧ ¬ sharpEMAdherent V H i ∧ V.mem (V.succ c) i ∧
    (∀ t, V.mem (V.succ c) t → V.mem t i → ¬ V.mem t Y ∧ ¬ sharpEMAdherent V H t) ∧
    relativeLast V (sharpMarkedDefBase V A) i U ∧
    relativeLast V (sharpMarkedDefBase V A) (V.succ c) X ∧
    relativeLast V (sharpMarkedDefBase V A) c B ∧
    V.mem p G.C ∧ V.mem d G.C ∧ V.atPair G.Bdy p d ∧
    ¬ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d ∧ ¬ sharpEMGuarded G d ∧
    V.Map a V.omega X ∧ (∃ h, V.mem h V.omega ∧ ¬ V.mem (V.app a h) B) ∧
    ¬ V.mem y U ∧ sharpEMLeastFailure V W Q T d a y ∧ sharpEMEscapeCases G A γ σ L i v W T d a

theorem SharpEMRealizationTest.gap (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (g : sharpEMCutFrame V A v W Q D F T) :
    sharpEMIsolatedReturns G A Y H ↔ ¬ sharpEMGapTrial G A γ σ L Y v W Q T H := by
  constructor
  · rintro ok ⟨i,c,U,X,B,p,d,a,y,iy,off,ci,gap,lu,lx,lb,pc,dc,pd,nq,ng,am,new,out,fail,_⟩
    obtain ⟨t,W',Q',D',F',T',ht,it,r,no⟩ :=
      ok _ iy off _ ci gap _ _ _ lu lx lb _ _ _ _ pc dc pd nq ng am new out
    obtain ⟨oi,_,iv,_⟩ := q.ord iy
    have oc := ord_mem oi ci
    have xw := (sharp_actual_em_canonical_initial g.1.1 g.1.2 oc (.inr (g.1.1.1 _ iv _ ci)) lx).1
    have xr := (sharp_actual_em_canonical_initial r.1.1 r.1.2 oc (.inr (r.1.1.1 _ it _ ci)) lx).1
    exact no ((sharp_actual_em_adherent_graph G q.facts.bound q.facts.mark q.tail
      (.inl q.hv) ht g r xw xr pc dc pd am _).mp fail)
  intro none i iy off c ci gap U X B lu lx lb p d a y pc dc pd nq ng am new out
  obtain ⟨oi,_,iv,_⟩ := q.ord iy
  refine ⟨_,_,_,_,_,_,.inl q.hv,iv,g,?_⟩
  intro fail
  obtain ⟨_,_,_,_,f,_⟩ := sharp_actual_em_cut_frame oi lu
  have xu := (sharp_actual_em_canonical_initial oi f.1.2 (ord_mem oi ci) (.inr ci) lx).1
  exact none ⟨i,c,U,X,B,p,d,a,y,iy,off,ci,gap,lu,lx,lb,pc,dc,pd,nq,ng,am,new,out,fail,
    q.cases_of_escape G dc iy f g (sharp_em_map_widen am xu) fail out⟩

end IU13B2.Dyadic.InternalTree.Loom
