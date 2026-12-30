import SharpActualEMDepth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ b i j X K W O Q C D E F S T : V.obj}
  {H : V.obj → Prop} {G : SharpEMDecoder V} {ρ : V.obj → V.obj}

def sharpEMDepthClosed (V : ZFCModel.{0}) (ρ : V.obj → V.obj) (i : V.obj) :=
  ∀ b, V.mem b i → V.mem (ρ b) (V.succ i)

theorem SharpEMDepth.above (dep : SharpEMDepth G A H ρ) (oi : V.Ordinal i)
    (hi : H i) : sharpEMDepthClosed V ρ i := by
  intro b bi
  obtain ⟨K,O,C,E,S,f⟩ := sharp_actual_em_cut_at A oi
  obtain ⟨_,_,_,_,_,low⟩ := sharp_actual_em_cut_at A (ord_mem oi bi)
  apply (dep.read _ _ _ _ _ _ _ _ _ _ bi ((V.mem_succ _ _).mpr (.inr rfl))
    hi (sharp_actual_em_order_last low.1.2) (sharp_actual_em_order_last f.1.2) f).mp
  exact fun _ _ _ _ _ _ _ _ bad => bad.1

/-- On a limit of tail points the strict inequality below holds separately
at every proper input level. No external induction on the codes is used. -/
theorem SharpEMDepth.accum (dep : SharpEMDepth G A H ρ) (hi : sharpEMAccum V H i) :
    ∀ b, V.mem b i → V.mem (ρ b) i := by
  intro b bi
  obtain ⟨h,hh,bh,lt⟩ := hi.2.2 _ bi
  have le := dep.above (ord_mem hi.1 lt) hh b bh
  exact ((V.mem_succ _ _).mp le).elim (hi.1.1 _ lt _) (fun e => e.symm ▸ lt)

theorem SharpEMDepth.adherent (dep : SharpEMDepth G A H ρ) (oi : V.Ordinal i)
    (hi : sharpEMAdherent V H i) : sharpEMDepthClosed V ρ i := by
  rcases hi with h|h
  · exact dep.above oi h
  exact fun b bi => (V.mem_succ _ _).mpr (.inl (dep.accum h b bi))

theorem SharpEMDepth.at_cap (dep : SharpEMDepth G A H ρ)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) (hj : H j) :
    sharpEMNegativeClosed G K W Q T ↔ sharpEMDepthClosed V ρ i := by
  rw [sharp_actual_em_depth_all G f g ij lim]
  have test (b X) (bi : V.mem b i) (level : relativeLast V (sharpMarkedDefBase V A) b X) :=
    dep.read _ _ _ _ _ _ _ _ _ _ bi ((V.mem_succ _ _).mpr (.inl ij)) hj level
      (sharp_actual_em_order_last f.1.2) g
  constructor
  · intro all b bi
    obtain ⟨_,_,_,_,_,low⟩ := sharp_actual_em_cut_at A (ord_mem f.1.1 bi)
    have l := sharp_actual_em_order_last low.1.2
    exact (test _ _ bi l).mp (all _ _ bi l)
  exact fun ok _ _ bi l => (test _ _ bi l).mpr (ok _ bi)

/-- Exact off-tail case with an upper endpoint closed under the computed
depth. Comparing through a still higher tail cap also proves necessity. -/
theorem SharpEMDepth.iff_of_upper (dep : SharpEMDepth G A H ρ)
    (og : V.Ordinal γ) (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (li : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (lj : ¬ ∃ z, V.mem z j ∧ j = V.succ z) (cj : sharpEMDepthClosed V ρ j) :
    sharpEMNegativeClosed G K W Q T ↔ sharpEMDepthClosed V ρ i := by
  obtain ⟨t,ht,jt⟩ := sharp_actual_em_receiver_cofinal og tail.blocks j g.1.1
  obtain ⟨_,_,_,_,_,h⟩ := sharp_actual_em_cut_at A (tail.ord _ ht).1
  have it := h.1.1.1 _ jt _ ij
  have closed := (dep.at_cap g h jt lj ht).mpr cj
  rw [← dep.at_cap f h it li ht]
  exact sharp_actual_em_depth_rows_agree G g h jt closed (sharp_actual_em_cut_sub f g ij) K

theorem sharp_actual_em_adherent_return (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (hi : sharpEMAdherent V H i) (hj : sharpEMAdherent V H j)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) : sharpEMNegativeClosed G K W Q T := by
  obtain ⟨ρ,dep⟩ := sharp_actual_em_depth G og ag tail
  have lim : ∀ r, sharpEMAdherent V H r → ¬ ∃ z, V.mem z r ∧ r = V.succ z :=
    fun _ h => h.elim (sharp_actual_em_forcing_tail_limit ag tail) sharp_actual_em_accum_limit
  exact (dep.iff_of_upper og tail f g ij (lim _ hi) (lim _ hj) (dep.adherent g.1.1 hj)).mpr
    (dep.adherent f.1.1 hi)

end IU13B2.Dyadic.InternalTree.Loom
