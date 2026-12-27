import IU885Tests

/-! The vertical witnesses for an arbitrary internal test can themselves
be chosen by a single internal Borel readout on a fair conull set. Each
internal precision has a closed good piece with finite prefix lookups. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {D Q F W A H G E : M}

def Selected (F A H G E : M) :=
  Sub E (power ωₘ) ∧ FairAE ωₘ (fun r => r ∈ₘ E) ∧
    ∀ r t, r ∈ₘ E → edge G r t → Threshold F A H r t

def ThresholdPair (F A H p : M) :=
  ∃ r t, IsOP r t p ∧ Tape r ∧ Tape t ∧ Threshold F A H r t

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem threshold_graph (F A H : M) :
    ∃ R, ∀ p, p ∈ₘ R ↔ ThresholdPair F A H p := by
  obtain ⟨R,e⟩ := separation (prod (power ωₘ) (power ωₘ)) (ThresholdPair F A H)
    (by iu884_formula)
  refine ⟨R,fun p => (e p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨r,t,h,a,b,_⟩
  rw [op_spec.mp h]
  exact op_mem.mpr ⟨power_spec.mpr a,power_spec.mpr b⟩

theorem threshold_readout (ad : AD M) (g : MapOn F D Q) (w : Ultra Q W)
    (p : MartinImage F Q W) (u : Rows Q W A H) :
    ∃ G C E, Readout G C ∧ Selected F A H G E := by
  obtain ⟨R,e⟩ := threshold_graph F A H
  have t : IU821FO.Typed (model M) R := by
    intro z hz
    obtain ⟨r,y,k,a,b,_⟩ := (e z).mp hz
    exact ⟨⟨r,a⟩,⟨y,b⟩,op_spec.mp k⟩
  have l : IU821FO.Total (model M) R := by
    intro r
    obtain ⟨y,b,k⟩ := thresholds g w p u r.v r.sub
    exact ⟨⟨y,b⟩,(e _).mpr ⟨r.v,y,op_spec.mpr rfl,r.sub,b,k⟩⟩
  obtain ⟨G,C,B,a,b,v⟩ := IU821FO.printed_local_selection_measure_821 (model M)
    (history_AD ad) R t l
  obtain ⟨codes,read⟩ := readout a
  obtain ⟨E,m,z,f⟩ := conull b
  refine ⟨G,codes,E,read,m,z,?_⟩
  intro r y hr k
  let x : Bitstream M := ⟨r,power_spec.mp (m r hr)⟩
  let j : Bitstream M := ⟨y,(Graph.typed read.1 k).2⟩
  have h : op r y ∈ₘ R := v x j ((f x).mp hr) (edge_iff.mp k)
  obtain ⟨r',y',o,_,_,d⟩ := (e _).mp h
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp o)
  exact d

def Lookups (G K : M) :=
  ∀ i, i ∈ₘ ωₘ → ∃ n, n ∈ₘ ωₘ ∧
    ∀ r s, r ∈ₘ K → s ∈ₘ K → Agree n r s →
      ∀ t, t ∈ₘ i → (Bit G t r ↔ Bit G t s)

def LookupPieces (G E : M) :=
  ∀ k, k ∈ₘ ωₘ → ∃ K, Sub K E ∧ PrefixClosed (fun x => x ∈ₘ K) ∧
    Lookups G K ∧ OuterAbove ωₘ (fun x => ¬x ∈ₘ K) (num 1) k

theorem lookup_pieces {C : M} (a : Readout G C) (e : Selected F A H G E) :
    LookupPieces G E := by
  intro k hk
  obtain ⟨K,s,h,m,t⟩ := Pieces.large_readout a e.1 e.2.1 hk
  have p := sub_trans s e.1
  exact ⟨K,s,h,finite_read p h ((Column.readout_continuous a p).mp m),t⟩

end InvariantsUniversality.Internal884.Q885
