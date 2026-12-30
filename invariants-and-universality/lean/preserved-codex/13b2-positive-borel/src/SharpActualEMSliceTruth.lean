import SharpActualEMFrameReader
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V} {B K W C E S D F T : V.obj}

/-- An internal subgraph containing the root is closed under both
implication edges and has no quantifier edges. -/
def sharpEMNoQuantifier (V : ZFCModel.{0}) (C Fl Fr Bdy c : V.obj) : Prop :=
  ∃ D, V.sub D C ∧ V.mem c D ∧ ∀ d, V.mem d D →
    (∀ e, V.atPair Fl d e ∨ V.atPair Fr d e → V.mem e D) ∧ (∀ e, ¬ V.atPair Bdy d e)

/-- Recover rows for the displayed assignment stock and truth set themselves. -/
theorem sharp_actual_em_slice_reader (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V B K C E S) :
    C = G.C ∧ ∃ X I R L, SharpEMReads G K B E X I S R L := by
  obtain ⟨E',X,I,S',R,L,frame,read⟩ := sharp_actual_em_literal_frame_rows G K B
  refine ⟨(sharp_actual_em_frame_reader f read).1,X,I,R,L,?_⟩
  obtain ⟨J,p,syn,env,_,rfl,rfl⟩ := f
  obtain ⟨J',p',syn',env',_,rfl,rfl⟩ := frame
  obtain ⟨_,ee,ss⟩ := sharp_actual_em_ticket_frames syn syn' env env'
  rw [ee,ss]
  exact read

/-- The identity on K is a collapse whose source is K inside W.
Only counterexamples in the large truth relation have to reflect. -/
theorem sharp_actual_em_slice_truth
    (small : sharpEMTicketFrame V B K C E S) (big : sharpEMTicketFrame V B W D F T)
    (sub : V.sub K W) (h : sharpEMReflectFalse G K W T) :
    ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a) := by
  obtain ⟨hc,_,_,_,_,sk⟩ := sharp_actual_em_slice_reader G small
  obtain ⟨_,_,_,_,_,sw⟩ := sharp_actual_em_slice_reader G big
  obtain ⟨J,r⟩ := V.relate K K (V.env K) (fun s => s 0 = s 1) (by int16410)
  change V.Rel K K J (fun x y => x = y) at r
  obtain ⟨jm,j⟩ := r.map (fun x xk => ⟨x,xk,rfl,fun _ _ e => e.symm⟩)
  have ji : V.InjOn J K := fun x y xk yk eq => (j _ xk).trans (eq.trans (j _ yk).symm)
  have jo : V.Onto J K K := fun x xk => ⟨x,xk,(j _ xk).symm⟩
  have mem (x y : V.obj) (xk : V.mem x K) (yk : V.mem y K) :
      V.mem (V.app J x) (V.app J y) ↔ V.mem x y := by rw [← j _ xk,← j _ yk]
  have mark (x : V.obj) (xk : V.mem x K) : V.mem (V.app J x) B ↔ V.mem x B := by rw [← j _ xk]
  have all := sharp_actual_em_all_code_collapse sw sk sub jm ji jo mem mark h
  intro c a cc ae
  have am := (sk.env _).mp ae
  rw [hc] at cc
  apply Iff.symm
  refine all c a a cc am am ?_
  intro n x y nx ny
  exact (r.2 _ _ (pair_domain am nx).2 (pair_domain am ny).2).mpr
    ((map_at am nx).symm.trans (map_at am ny))

end IU13B2.Dyadic.InternalTree.Loom
