import SharpActualEMCrossUnify
import SharpActualEMCrossMarked
import SharpActualEMCrossFixed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

def sharpEMCrossCarrier (V : ZFCModel.{0}) (A U : V.obj) :=
  ∀ (w : Nat → V.obj) (P r : V.obj), V.Product V.omega V.omega P →
    sharpEMPaddedCodes V P (w 0) → SharpEMGrammarAt V A w r →
    SharpEMNameDomain V A w U ∧
    sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe

theorem SharpEMRealizationTest.cross_carriers (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D F T) :
    sharpEMCrossCarrier V A W ∧
    ∀ i u U, sharpEMRealizingLevel V A γ σ σ L L i u U → sharpEMCrossCarrier V A U := by
  obtain ⟨_,_,_,_,_,ht,high⟩ := q.high
  exact ⟨fun _ _ _ => q.cross_domain cut,fun _ _ _ low _ _ _ p stock g =>
    ⟨low.name_domain p stock g,low.probe high q.tail (.inr ht) p stock g⟩⟩

structure SharpEMCrossCommon (V : ZFCModel.{0}) (A U W N : V.obj) : Prop where
  hull : SharpEMCrossHull V U W N
  mark : V.mem A N
  nat : V.sub V.omega N
  omega : V.mem V.omega N
  cl : SharpEMMountClosure V N
  levels : ∀ i K, V.Ordinal i → V.sub i N →
    relativeLast V (sharpMarkedDefBase V A) i K → V.sub K N

theorem sharp_actual_em_cross_common (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D F T)
    (left : sharpEMCrossCarrier V A U) (right : sharpEMCrossCarrier V A W)
    {rel : V.obj → V.obj → Prop} (r : V.Rel U W R rel)
    (aa : rel A A) (base : sharpEMCross V G.C U W S T R) :
    ∃ N, SharpEMCrossCommon V A U W N ∧
      (∀ x, V.mem x U → V.mem x W → rel x x → V.mem x N) ∧
      sharpEMCrossOver V G.C U W S T R N := by
  obtain ⟨w,P,k,pr,stock,grammar,_⟩ := sharp_actual_em_limit_mount V A
  obtain ⟨du,pu⟩ := left _ _ _ pr stock grammar
  obtain ⟨dw,pw⟩ := right _ _ _ pr stock grammar
  obtain ⟨N,h,an,inc,over⟩ := sharp_actual_em_cross_unify G f g r aa du.mark dw.mark base
  obtain ⟨oh,on',cl,_⟩ := sharp_actual_em_cross_ops h du dw an
  exact ⟨N,⟨h,an,oh,on',cl,fun _ _ => h.marked pr stock grammar du dw pu pw an⟩,inc,over⟩

end IU13B2.Dyadic.InternalTree.Loom
