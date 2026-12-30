import SharpActualEMReceiverCodes
import SharpActualEMUniformTicket
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
open sharpEMUniform

theorem sharp_actual_em_uniform_segment (X R f : Nat) :
    sharpEMUniform (fun V s => Segment V (s X) (s R) (s f)) := by
  unfold Segment
  emUniformD

theorem sharp_actual_em_uniform_square (α X R : Nat) :
    sharpEMUniform (fun V s => ordinalSquare V (s α) (s X) (s R)) := by
  unfold ordinalSquare Sets.Product Rel Sets.Ordinal Sets.isTrans
  emUniformD

/-- Both the ordinal-square order and its entire predecessor graph
are part of the uniform address certificate. -/
theorem sharp_actual_em_uniform_tape (α X R β f : Nat) :
    sharpEMUniform (fun V s => Tape V (s α) (s X) (s R) (s β) (s f)) := by
  have d : sharpEMUniform (fun V s =>
      ordinalSquare V (s α) (s X) (s R) ∧ V.Ordinal (s β) ∧
      (V.Map (s f) (s X) (s β) ∧ V.Onto (s f) (s X) (s β)) ∧
      (V.Map (s f) (s X) (s β) ∧ V.InjOn (s f) (s X)) ∧
      Segment V (s X) (s R) (s f)) := by
    apply both (sharp_actual_em_uniform_square α X R)
    apply both
    · unfold Sets.Ordinal Sets.isTrans
      emUniformD
    exact (uni_em_ticket_surjection_def f X β).both
      ((sharpEMUniform.injection f X β).both (sharp_actual_em_uniform_segment X R f))
  apply d.congr
  intro V s
  exact ⟨fun ⟨sq,o,⟨m,onto⟩,⟨_,inj⟩,prev⟩ => ⟨sq,o,m,onto,inj,prev⟩,
    fun t => ⟨t.square,t.ord,⟨t.map,t.onto⟩,⟨t.map,t.inj⟩,t.previous⟩⟩

/-- Replace all applications in the bit law by actual graph entries.
The tape square guarantees the address argument is in the map domain. -/
theorem sharp_actual_em_uniform_marked (α X R β f B T u x : Nat) :
    sharpEMUniform (fun V s =>
      Marked V (s α) (s X) (s R) (s β) (s f) (s B) (s T) (s u) (s x)) := by
  have d : sharpEMUniform (fun V s =>
      Tape V (s α) (s X) (s R) (s β) (s f) ∧
      V.sub (s B) (s β) ∧ V.isTrans (s T) ∧ V.mem (s x) (s T) ∧
      (V.Map (s u) (s α) (s T) ∧ V.Onto (s u) (s α) (s T)) ∧
      ∀ i j, V.mem i (s α) → V.mem j (s α) →
        ∃ p q a b, p = V.ordered i j ∧ V.atPair (s f) p q ∧
          V.atPair (s u) i a ∧ V.atPair (s u) j b ∧
          (V.mem q (s B) ↔ V.mem a b ∨ (i = j ∧ a = s x))) := by
    apply both (sharp_actual_em_uniform_tape α X R β f)
    apply both (sharpEMUniform.sub B β)
    apply both
    · unfold Sets.isTrans
      emUniformD
    apply both (atom x T)
    apply both (uni_em_ticket_surjection_def u α T)
    emUniformD
  apply d.congr
  intro V s
  constructor
  · rintro ⟨tape,sub,tr,root,⟨m,onto⟩,read⟩
    refine ⟨tape,sub,tr,root,m,onto,fun i j hi hj => ?_⟩
    obtain ⟨_,q,a,b,rfl,fq,ia,jb,bit⟩ := read i j hi hj
    rw [map_at tape.map fq,map_at m ia,map_at m jb]
    exact bit
  · intro h
    refine ⟨h.addresses,h.bounded,h.trans,h.root,⟨h.map,h.total⟩,fun i j hi hj => ?_⟩
    have px := (h.addresses.square.2.1 _).mpr ⟨i,j,hi,hj,rfl⟩
    exact ⟨_,_,_,_,rfl,(h.addresses.map.2 _ px).2,(h.map.2 _ hi).2,
      (h.map.2 _ hj).2,h.bit _ _ hi hj⟩

theorem sharp_actual_em_uniform_codes (b x : Nat) :
    sharpEMUniform (fun V s => sharpEMCodes V (s b) (s x)) := by
  unfold sharpEMCodes
  repeat apply sharpEMUniform.some
  exact sharp_actual_em_uniform_marked 6 5 4 3 2 (b+7) 1 0 (x+7)

end IU13B2.Dyadic.InternalTree.Loom
