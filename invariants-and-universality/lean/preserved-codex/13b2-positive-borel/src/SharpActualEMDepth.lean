import SharpActualEMDepthCap
import SharpActualEMLocalDepth
import SharpActualEMAccumSelection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ b i j t X K W O Q C D E F S T : V.obj} {H : V.obj → Prop}

/-- A depth records the least ordinal strictly above b sufficient for
every actual return on the level at b. The same value is used at every
higher tail cap. No global truth predicate is supplied as a parameter. -/
structure SharpEMDepth (G : SharpEMDecoder V) (A : V.obj) (H : V.obj → Prop)
    (ρ : V.obj → V.obj) : Prop where
  ord : ∀ b, V.Ordinal b → V.Ordinal (ρ b)
  strict : ∀ b, V.Ordinal b → V.mem b (ρ b)
  read : ∀ b X i K t W Q D F T, V.mem b i → V.mem i (V.succ t) → H t →
    relativeLast V (sharpMarkedDefBase V A) b X →
    relativeLast V (sharpMarkedDefBase V A) i K →
    sharpEMCutFrame V A t W Q D F T →
    (sharpEMDepthRows G X K W Q T ↔ V.mem (ρ b) (V.succ i))

private theorem emDepthOne (G : SharpEMDecoder V) (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ) (b : V.obj) :
    ∃ q, V.Ordinal b → V.Ordinal q ∧ V.mem b q ∧
      ∀ X i K t W Q D F T, V.mem b i → V.mem i (V.succ t) → H t →
        relativeLast V (sharpMarkedDefBase V A) b X →
        relativeLast V (sharpMarkedDefBase V A) i K →
        sharpEMCutFrame V A t W Q D F T →
        (sharpEMDepthRows G X K W Q T ↔ V.mem q (V.succ i)) := by
  by_cases ob : V.Ordinal b
  case neg => exact ⟨b,fun o => (ob o).elim⟩
  obtain ⟨s,hs,bs⟩ := sharp_actual_em_receiver_cofinal og tail.blocks b ob
  have os := (tail.ord _ hs).1
  obtain ⟨U,R,N,L,M,f⟩ := sharp_actual_em_cut_at A os
  obtain ⟨B,_,_,_,_,low⟩ := sharp_actual_em_cut_at A ob
  have lb := sharp_actual_em_order_last low.1.2
  obtain ⟨q,oq,bq,qs,read⟩ := sharp_actual_em_local_depth G f bs lb
  refine ⟨q,fun _ => ⟨oq,bq,?_⟩⟩
  intro X i K t W Q D F T bi it ht lx lk h
  have bt := ((V.mem_succ _ _).mp it).elim (fun ij => h.1.1.1 _ ij _ bi) (fun e => e ▸ bi)
  have eq : X = B := by
    obtain ⟨_,r,u⟩ := lx
    obtain ⟨_,r',v⟩ := lb
    exact sharp_marked_histories_overlap ob ob r r' _ _ _ u v
  subst X
  rw [← sharp_actual_em_depth_cap G og ag tail hs ht f h bs bt lb K]
  have oi := ord_mem (sharp_em_succ_ordinal h.1.1) it
  rcases sharp_actual_em_receiver_compare oi os with eq|lt|gt
  · exact read _ _ bi ((V.mem_succ _ _).mpr (.inr eq)) lk
  · exact read _ _ bi ((V.mem_succ _ _).mpr (.inl lt)) lk
  have qi : V.mem q i := ((V.mem_succ _ _).mp qs).elim (oi.1 _ gt q) (fun e => e.symm ▸ gt)
  obtain ⟨O,C,E,S,k,_⟩ := sharp_actual_em_cut_frame oi lk
  have uk := sharp_actual_em_cut_sub f k gt
  exact ⟨fun _ => (V.mem_succ _ _).mpr (.inl qi),fun _ _ _ _ _ _ _ _ _ ly => uk _ ly.1⟩

theorem sharp_actual_em_depth (G : SharpEMDecoder V) (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ) :
    ∃ ρ, SharpEMDepth G A H ρ := by
  let pick := emDepthOne G og ag tail
  have spec (b) := Classical.choose_spec (pick b)
  refine ⟨fun b => Classical.choose (pick b),fun b ob => (spec b ob).1,
    fun b ob => (spec b ob).2.1,?_⟩
  intro b X i K t W Q D F T bi it ht lx lk h
  have ob := ord_mem (ord_mem (sharp_em_succ_ordinal h.1.1) it) bi
  exact (spec b ob).2.2 _ _ _ _ _ _ _ _ _ bi it ht lx lk h

end IU13B2.Dyadic.InternalTree.Loom
