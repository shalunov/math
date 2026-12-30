import SharpActualEMTupleBlock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P : V.obj → Prop} {γ : V.obj}

/-- One ordinal bounds all the internal embeddings obtained by sending the
designated coordinate to omega and reading later coordinates from a block. -/
theorem sharp_actual_em_tuple_extract (ord : ∀ j, P j → V.Ordinal j ∧ V.mem γ j)
    (blocks : longBlocks V P) :
    ∃ v, V.Ordinal v ∧ V.mem V.omega v ∧
      ∀ n k, V.mem n V.omega → V.mem k n →
        ∃ l, V.Map l n v ∧ V.app l k = V.omega ∧
          ∀ h m, V.mem h n → V.mem m n → V.mem h m → V.mem (V.app l h) (V.app l m) := by
  obtain ⟨G,_,gm,above,inc⟩ := blocks (V.succ V.omega) V.omega
    (sharp_em_succ_ordinal V.omega_ord) V.omega_ord
  have end' : V.mem V.omega (V.succ V.omega) := (V.mem_succ _ _).mpr (.inr rfl)
  let v := V.app G V.omega
  obtain ⟨pv,wv⟩ := above _ end'
  have ov : V.Ordinal v := (ord _ pv).1
  refine ⟨v,ov,wv,fun n k nw kn => ?_⟩
  have ok := ord_mem (ord_mem V.omega_ord nw) kn
  have nat (h : V.obj) (hn : V.mem h n) := V.omega_ord.1 _ nw _ hn
  have up (h : V.obj) (hn : V.mem h n) : V.mem h (V.succ V.omega) :=
    (V.mem_succ _ _).mpr (.inl (nat _ hn))
  obtain ⟨l,rel⟩ := V.relate n v (push k (push V.omega (V.env G))) (fun s =>
    (V.mem (s 0) (s 2) → s 1 = s 0) ∧ (s 0 = s 2 → s 1 = s 3) ∧
      (¬ V.mem (s 0) (s 2) → ¬ s 0 = s 2 → V.atPair (s 4) (s 0) (s 1))) (by int16410)
  change V.Rel n v l (fun h y => (V.mem h k → y = h) ∧ (h = k → y = V.omega) ∧
    (¬ V.mem h k → ¬ h = k → V.atPair G h y)) at rel
  obtain ⟨lm,read⟩ := rel.map (fun h hn => by
    by_cases hk : V.mem h k
    · have ne : h ≠ k := fun e => not_self V k (e ▸ hk)
      exact ⟨h,ov.1 _ wv _ (nat _ hn),⟨fun _ => rfl,fun e => (ne e).elim,
        fun no => (no hk).elim⟩,fun _ _ r => r.1 hk⟩
    by_cases eq : h = k
    · exact ⟨V.omega,wv,⟨fun yes => (hk yes).elim,fun _ => rfl,fun _ no => (no eq).elim⟩,
        fun _ _ r => r.2.1 eq⟩
    exact ⟨_,inc _ _ (up _ hn) end' (nat _ hn),⟨fun yes => (hk yes).elim,
      fun e => (eq e).elim,fun _ _ => (gm.2 _ (up _ hn)).2⟩,
      fun _ _ r => (map_at gm (r.2.2 hk eq)).symm⟩)
  refine ⟨l,lm,(read _ kn).2.1 rfl,fun h m hn mn hm => ?_⟩
  by_cases mk : V.mem m k
  · rwa [(read _ hn).1 (ok.1 _ mk _ hm),(read _ mn).1 mk]
  by_cases eq : m = k
  · rw [(read _ hn).1 (show V.mem h k from eq ▸ hm),(read _ mn).2.1 eq]
    exact nat _ hn
  rw [← map_at gm ((read _ mn).2.2 mk eq)]
  obtain ⟨pm,wm⟩ := above _ (up _ mn)
  by_cases hk : V.mem h k
  · rw [(read _ hn).1 hk]
    exact (ord _ pm).1.1 _ wm _ (nat _ hn)
  by_cases e : h = k
  · rwa [(read _ hn).2.1 e]
  rw [← map_at gm ((read _ hn).2.2 hk e)]
  exact inc _ _ (up _ hn) (up _ mn) hm

end IU13B2.Dyadic.InternalTree.Loom
