import SharpActualEMTicketSegments
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U R W S W' S' : V.obj}

theorem sharp_actual_em_order_def (V : ZFCModel.{0}) (u r : Nat) :
    V.D (fun s => SharpActualSetWellorder V (s u) (s r)) := by
  have d : V.D (fun s =>
      (∀ x, V.mem x (s u) → ¬ V.atPair (s r) x x) ∧
      (∀ x y z, V.mem x (s u) → V.mem y (s u) → V.mem z (s u) →
        V.atPair (s r) x y → V.atPair (s r) y z → V.atPair (s r) x z) ∧
      (∀ x y, V.mem x (s u) → V.mem y (s u) → x = y ∨ V.atPair (s r) x y ∨ V.atPair (s r) y x) ∧
      ∀ B, V.sub B (s u) → (∃ x, V.mem x B) →
        ∃ x, V.mem x B ∧ ∀ y, V.mem y B → x = y ∨ V.atPair (s r) x y) := by
    unfold Sets.sub
    int16410
  exact d.congr fun _ => ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.irrefl,h.trans,h.linear,h.least⟩⟩

def sharpEMStartOrder (V : ZFCModel.{0}) (A U R W S : V.obj) : Prop :=
  ((∀ x, ¬ V.mem x U) ∧ (∀ x, V.mem x W ↔ x = U) ∧ (∀ x, ¬ V.mem x S)) ∨
  ((∃ x, V.mem x U) ∧ sharpEMSuccessor V A U R W S)

theorem sharp_actual_em_start_order_def
    (d : ∀ a u r w t, V.D (fun s => sharpEMSuccessor V (s a) (s u) (s r) (s w) (s t)))
    (a u r w t : Nat) : V.D (fun s => sharpEMStartOrder V (s a) (s u) (s r) (s w) (s t)) := by
  unfold sharpEMStartOrder
  apply D.either
  · int16410
  · apply D.both
    · int16410
    · exact d _ _ _ _ _

theorem sharp_actual_em_start_order_unique (h : sharpEMStartOrder V A U R W S)
    (k : sharpEMStartOrder V A U R W' S') : W = W' ∧ S = S' := by
  rcases h with ⟨none,hw,hs⟩|⟨⟨x,xu⟩,h⟩ <;> rcases k with ⟨none',kw,ks⟩|⟨⟨y,yu⟩,k⟩
  · exact ⟨V.laws.ext _ _ (fun z => (hw z).trans (kw z).symm),
      V.laws.ext _ _ (fun z => iff_of_false (hs z) (ks z))⟩
  · exact (none _ yu).elim
  · exact (none' _ xu).elim
  · exact sharp_actual_em_successor_unique h k

theorem sharp_actual_em_start_order_exists (tr : V.isTrans U) (wo : SharpActualSetWellorder V U R)
    (d : sharpMarkedDefBase V A U W) : ∃ S, sharpEMStartOrder V A U R W S ∧
      V.Rel W W S (V.atPair S) ∧ ∀ x, V.mem x W → ¬ V.atPair S x x := by
  rcases d with ⟨h,w⟩|⟨ne,d⟩
  · subst U W
    refine ⟨V.empty,.inl ⟨V.laws.empty_spec,?_,V.laws.empty_spec⟩,⟨?_,fun _ _ _ _ => Iff.rfl⟩,
      fun _ _ => V.laws.empty_spec _⟩
    · intro x
      exact (V.laws.pair_spec _ _ _).trans or_self_iff
    · exact fun _ h => (V.laws.empty_spec _ h).elim
  · obtain ⟨S,h,o,r⟩ := sharp_actual_em_successor_exists tr wo d
    have nz : ∃ x, V.mem x U := Classical.byContradiction fun no =>
      ne (V.laws.ext _ _ fun x => iff_of_false (fun h => no ⟨x,h⟩) (V.laws.empty_spec _))
    exact ⟨S,.inr ⟨nz,h⟩,r,o.irrefl⟩

end IU13B2.Dyadic.InternalTree.Loom
