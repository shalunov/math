import SharpActualEMDepthOrder
import SharpActualEMFirstDepth
import SharpActualEMDepthClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ b i j X K W O Q C D E F S T : V.obj}
  {H : V.obj → Prop} {G : SharpEMDecoder V} {ρ : V.obj → V.obj}

/-- At a nonclosed limit the obstruction starts at a successor, and
there is no point of H between that input (exclusive) and i (inclusive). -/
def sharpEMDepthBreak (V : ZFCModel.{0}) (H : V.obj → Prop) (ρ : V.obj → V.obj) (i : V.obj) :=
  ∃ c, V.mem (V.succ c) i ∧ V.mem i (ρ (V.succ c)) ∧
    (∀ z, V.mem z (V.succ c) → V.mem (ρ z) (V.succ i)) ∧
    ∀ r, H r → V.mem (V.succ c) r → V.mem i r

theorem SharpEMDepth.escape (dep : SharpEMDepth G A H ρ)
    (og : V.Ordinal γ) (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (oi : V.Ordinal i) (li : ¬ ∃ z, V.mem z i ∧ i = V.succ z) :
    ¬ sharpEMDepthClosed V ρ i ↔ sharpEMDepthBreak V H ρ i := by
  constructor
  · intro no
    obtain ⟨t,ht,it⟩ := sharp_actual_em_receiver_cofinal og tail.blocks i oi
    obtain ⟨_,_,_,_,_,f⟩ := sharp_actual_em_cut_at A oi
    obtain ⟨_,_,_,_,_,g⟩ := sharp_actual_em_cut_at A (tail.ord _ ht).1
    obtain ⟨c,b,X,bi,_,eq,x,bad,earlier⟩ := sharp_actual_em_first_depth G f g it li
      (fun cl => no ((dep.at_cap f g it li ht).mp cl))
    subst b
    have read (z Y) (zi : V.mem z i) (level : relativeLast V (sharpMarkedDefBase V A) z Y) :=
      dep.read _ _ _ _ _ _ _ _ _ _ zi ((V.mem_succ _ _).mpr (.inl it)) ht level
        (sharp_actual_em_order_last f.1.2) g
    have nle : ¬ V.mem (ρ (V.succ c)) (V.succ i) := fun h => bad ((read _ _ bi x).mpr h)
    have large : V.mem i (ρ (V.succ c)) := by
      rcases sharp_actual_em_receiver_compare oi (dep.ord _ (ord_mem oi bi)) with e|lt|lt
      · exact (nle ((V.mem_succ _ _).mpr (.inr e.symm))).elim
      · exact lt
      exact (nle ((V.mem_succ _ _).mpr (.inl lt))).elim
    refine ⟨_,bi,large,?_,?_⟩
    · intro z zb
      have zi := oi.1 _ bi _ zb
      obtain ⟨_,_,_,_,_,h⟩ := sharp_actual_em_cut_at A (ord_mem oi zi)
      have level := sharp_actual_em_order_last h.1.2
      exact (read _ _ zi level).mp (earlier _ _ zb level)
    · intro r hr br
      have ord := (tail.ord _ hr).1
      rcases (V.mem_succ _ _).mp (dep.above ord hr _ br) with lt|eq
      · exact ord.1 _ lt _ large
      exact eq ▸ large
  rintro ⟨c,bi,lt,_⟩ ok
  rcases (V.mem_succ _ _).mp (ok _ bi) with h|h
  · exact IU16410.not_self V _ (oi.1 _ h _ lt)
  exact IU16410.not_self V _ (h ▸ lt)

end IU13B2.Dyadic.InternalTree.Loom
