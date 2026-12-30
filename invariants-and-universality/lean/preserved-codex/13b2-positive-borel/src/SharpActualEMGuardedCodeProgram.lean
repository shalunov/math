import SharpActualEMGuardedCodeAppend
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom.GuardedCode
variable {V : ZFCModel.{0}} {P L n e r i k : V.obj}

private theorem notChild {a : Nat} (small : a < 5) :
    ¬ V.mem (sharpTag V a) (sharpChildrenTags V) := by
  intro h
  unfold sharpChildrenTags at h
  obtain ⟨x,hx,ha⟩ := (V.laws.union_spec _ _).mp h
  rcases (V.laws.pair_spec _ _ _).mp hx with rfl|rfl
  · rcases (V.laws.pair_spec _ _ _).mp ha with e|e
    · exact emCompiler_sharp_distinct_tags V (by omega) e
    · exact emCompiler_sharp_distinct_tags V (by omega) e
  · exact emCompiler_sharp_distinct_tags V (a := a) (b := 7) (by omega)
      (((V.laws.pair_spec _ _ _).mp ha).elim id id)

private theorem opMasks (V : ZFCModel.{0}) :
    V.mem (V.pair (sharpTag V 5) (sharpTag V 6)) (sharpLiteralMasks V) ∧
    V.mem (V.pair (sharpTag V 7) (sharpTag V 7)) (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  constructor
  · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

/-- Add the atom, implication and universal instruction above the old
bounded region. Use the old root rank for the atom and its successive
ordinals for the two connective ranks. -/
theorem Program.guard (p : Program V P L n e r) (il : V.mem i L) (kw : V.mem k V.omega) :
    ∃ e' r', Program V P (V.succ (V.succ (V.succ n))) (V.succ (V.succ (V.succ n))) e' r' ∧
      (∀ h u v, V.mem u L → (sharpTagAt V e h u v ↔ sharpTagAt V e' h u v)) ∧
      (∀ h v, sharpTagAt V e' h n v ↔
        Entry (V := V) (sharpTag V 2) (sharpTag V 3) V.empty (V.succ k) h v) ∧
      (∀ h v, sharpTagAt V e' h (V.succ n) v ↔
        Entry (V := V) (sharpTag V 5) (sharpTag V 6) n i h v) ∧
      sharpTagAt V e' (sharpTag V 7) (V.succ (V.succ n)) (V.succ n) := by
  have tag := emCompiler_sharp_tag_natural V
  have sw := V.laws.infinity.1.2
  have self (j : V.obj) : V.mem j (V.succ j) := (V.mem_succ _ _).mpr (.inr rfl)
  have up (u : V.obj) (ul : V.mem u L) : V.mem u (V.succ n) :=
    (V.mem_succ _ _).mpr (.inl (p.sub _ ul))
  have iw := V.omega_ord.1 _ p.bound _ (p.sub _ il)
  have rw := (p.rank.2 _ iw).1
  obtain ⟨e₁,r₁,p₁,old₁,new₁,nr,ir⟩ := p.append (tag 2) (tag 3)
    V.laws.infinity.1.1 (sw _ kw) rw (emCompiler_sharp_mem_mask V)
    (fun ne => (emCompiler_sharp_distinct_tags V (by decide) ne).elim)
    (fun h => (notChild (by decide) h).elim) (fun h => (notChild (by decide) h).elim)
  obtain ⟨e₂,r₂,p₂,old₂,new₂,sr,_⟩ := p₁.append (tag 5) (tag 6)
    p.bound iw (sw _ rw) (opMasks V).1
    (fun ne => (emCompiler_sharp_distinct_tags V (by decide) ne).elim)
    (fun _ => ⟨self _,by rw [nr]; exact self _⟩)
    (fun _ => ⟨up _ il,by rw [ir _ il]; exact self _⟩)
  have prev : V.mem (V.succ n) (V.succ (V.succ n)) ∧
      V.mem (V.app r₂ (V.succ n)) (V.succ (V.succ (V.app r i))) :=
    ⟨self _,by rw [sr]; exact self _⟩
  obtain ⟨e₃,r₃,p₃,old₃,new₃,_,_⟩ := p₂.append (tag 7) (tag 7)
    p₁.bound p₁.bound (sw _ (sw _ rw)) (opMasks V).2
    (fun _ => rfl) (fun _ => prev) (fun _ => prev)
  have next (u : V.obj) (us : V.mem u (V.succ n)) :
      V.mem u (V.succ (V.succ n)) := (V.mem_succ _ _).mpr (.inl us)
  refine ⟨e₃,r₃,p₃,fun h u v ul => ?_,fun h v => ?_,fun h v => ?_,
    (new₃ _ _).mpr (.inl ⟨rfl,rfl⟩)⟩
  · exact (old₁ _ _ _ ul).trans ((old₂ _ _ _ (up _ ul)).trans (old₃ _ _ _ (next _ (up _ ul))))
  · exact (old₃ _ _ _ (next _ (self _))).symm.trans
      ((old₂ _ _ _ (self _)).symm.trans (new₁ _ _))
  · exact (old₃ _ _ _ (self _)).symm.trans (new₂ _ _)

end IU13B2.Dyadic.InternalTree.Loom.GuardedCode
