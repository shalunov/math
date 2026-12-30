import SharpActualEMCanonicalAt
import SharpActualEMLimitMount
import SharpActualEMLimitRank
import SharpActualEMRegisterMoves
import SharpActualEMRegisterCaps
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {a U A O γ B Move T Theory : V.obj}

/-- The original seed and the same collapse support every legal tape. -/
def sharpEMCanonicalModel (G : SharpEMDecoder V)
    (a U A O γ B Move T Theory : V.obj) : Prop :=
  sharpEMCanonicalAt V A a U O ∧
  ∃ Fixed Key Local Z α Stock E D I S R W H P Plus F E' D' I' S' R' W' Y J,
    SharpEMMount V B Move γ A Fixed Key Local Z α Stock ∧
    SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J ∧
    V.Rel G.C Local Theory (fun c w => V.atPair S c (V.app α w)) ∧
    V.Rel G.C Local Theory (fun c w => V.atPair S' c (V.app J (V.app α w))) ∧
    (∀ N Codes Words WordStock Default, V.Ordinal N → V.Map Codes N G.C →
      V.Map Words N WordStock → V.mem Default Z →
      (∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Z ∧ V.Map (V.app Words i) V.omega K) →
      sharpEMRegisterImages G U O H F Z P Plus T D' R' N Codes Words Default) ∧
    ((¬ ∃ j, V.mem j a ∧ a = V.succ j) → V.mem V.omega a →
      ∃ (v : Nat → V.obj), ∃ p k, V.Product V.omega V.omega p ∧
        sharpEMPaddedCodes V p (v 0) ∧ SharpEMGrammarAt V A v k ∧
        V.mem k U ∧ (∀ n, V.mem (v n) U) ∧ sharpEMMountedGrammar V A H F v ∧
        (∀ n, V.app F (v n) = v n) ∧ (∀ n, V.mem (v n) T) ∧
        ∀ f : Formula, sharpClassSat V.mem (fun x => V.mem x U) v f ↔
          sharpClassSat V.mem (fun x => V.mem x T) v f)

theorem sharp_actual_em_canonical_model (oa : V.Ordinal a) (ga : V.mem γ a)
    (ag : V.sub A γ) (level : relativeLast V (sharpMarkedDefBase V A) a U)
    (canon : sharpEMCanonicalAt V A a U O) (wo : sharpEMMinima V U O)
    (m : sharpEMBoundedModel G U A O γ B Move T Theory) :
    sharpEMCanonicalModel G a U A O γ B Move T Theory := by
  obtain ⟨Fixed,Key,Local,Z,α,Stock,E,D,I,S,R,W,H,P,Plus,F,E',D',I',S',R',W',Y,J,
    _,_,_,_,_,_,_,mount,q,_,_,_,_,_,_,_,_,old,new,_⟩ := m
  refine ⟨canon,Fixed,Key,Local,Z,α,Stock,E,D,I,S,R,W,H,P,Plus,F,E',D',I',S',R',W',Y,J,
    mount,q,old,new,fun _ _ _ _ _ on codes words dz legal =>
      sharp_actual_em_register_moves q wo on codes words dz legal,?_⟩
  intro lim wa
  obtain ⟨v,p,k,prod,stock,g,uniform⟩ := sharp_actual_em_limit_mount V A
  obtain ⟨vu,read⟩ := uniform a γ U oa lim wa ga ag level
  have az := (mount.seed _).mpr (.inl ((mount.names _).mpr (.inr rfl)))
  obtain ⟨k',g',ku⟩ := sharp_actual_em_limit_rank oa lim level (g.omega ▸ vu 1) prod stock g
  exact ⟨v,p,k',prod,stock,g',ku,vu,read G O Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J q az⟩
end IU13B2.Dyadic.InternalTree.Loom
