import IU13BNativeRule5BranchGame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel

namespace IU13B1.NativeGstar
variable {V : ZFCModel.{0}} {H L W Y A B Dec : V.obj}

private def DecodeWord (V : ZFCModel.{0}) (Dec B L W h row : V.obj) :=
  ∃ n w, V.atPair L h n ∧ V.atPair W h w ∧ V.Map row n B ∧
    ∀ j a b, V.atPair w j a → V.atPair Dec a b → V.atPair row j b

private theorem decoded_word {n p : V.obj} (dm : V.Map Dec A B) (pm : V.Map p n A) :
    ∃ row, V.Map row n B ∧
      ∀ j a b, V.atPair p j a → V.atPair Dec a b → V.atPair row j b := by
  obtain ⟨row,r⟩ := V.relate n B (push p (V.env Dec))
    (fun s => ∃ a, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) a (s 1)) (by sets16410)
  change V.Rel n B row (fun j b => ∃ a, V.atPair p j a ∧ V.atPair Dec a b) at r
  have rm := (r.map (by
    intro j jn
    obtain ⟨am,ja⟩ := pm.2 _ jn
    obtain ⟨bm,ab⟩ := dm.2 _ am
    refine ⟨_,bm,⟨_,ja,ab⟩,?_⟩
    rintro b' _ ⟨a',ja',ab'⟩
    rw [←map_at pm ja'] at ab'
    exact (map_at dm ab').symm)).1
  exact ⟨row,rm,fun _ _ _ ja ab =>
    (r.2 _ _ (pair_domain pm ja).1 (pair_domain dm ab).2).mpr ⟨_,ja,ab⟩⟩

/-- Compose the entire word from each history with its field decoder.
The word domains are internal naturals and may vary across histories. -/
theorem history_decoder_rows (dm : V.Map Dec A B)
    (lm : V.Map L H V.omega) (wm : V.Map W H Y)
    (stock : ∀ h, V.mem h H → V.Map (V.app W h) (V.app L h) A) :
    ∃ R Rows, V.Map Rows H R ∧ ∀ h, V.mem h H →
      V.Map (V.app Rows h) (V.app L h) B ∧
      ∀ j, V.mem j (V.app L h) →
        V.app (V.app Rows h) j = V.app Dec (V.app (V.app W h) j) := by
  obtain ⟨R,words⟩ := RankClock.Rule5.history_finite_words V B
  obtain ⟨Rows,rel⟩ := V.relate H R (push Dec (push B (push L (V.env W))))
    (fun s => DecodeWord V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold DecodeWord; sets16410)
  change V.Rel H R Rows (DecodeWord V Dec B L W) at rel
  obtain ⟨rm,rd⟩ := rel.map (by
    intro h hh
    obtain ⟨row,m,val⟩ := decoded_word dm (stock h hh)
    refine ⟨row,(words _).mpr ⟨_,(lm.2 _ hh).1,m⟩,
      ⟨_,_,(lm.2 _ hh).2,(wm.2 _ hh).2,m,val⟩,?_⟩
    rintro row' _ ⟨n,w,ln,ww,m',val'⟩
    rw [←map_at wm ww] at val'
    rw [←map_at lm ln] at m'
    apply V.map_ext m' m
    intro j jn
    obtain ⟨am,ja⟩ := (stock h hh).2 _ jn
    have ab := (dm.2 _ am).2
    exact (map_at m' (val' _ _ _ ja ab)).trans (map_at m (val _ _ _ ja ab)).symm)
  refine ⟨R,Rows,rm,?_⟩
  intro h hh
  obtain ⟨n,w,ln,ww,m,val⟩ := rd h hh
  rw [←map_at lm ln] at m
  rw [←map_at wm ww] at val
  refine ⟨m,?_⟩
  intro j jn
  obtain ⟨am,ja⟩ := (stock h hh).2 _ jn
  exact map_at m (val _ _ _ ja (dm.2 _ am).2)

private def ReadPrevious (V : ZFCModel.{0}) (Dec Ω z L W h u : V.obj) :=
  ∃ n w, V.atPair L h n ∧ V.atPair W h w ∧
    ((n = z ∧ u = z) ∨ ∃ j a, V.mem j Ω ∧ n = V.succ j ∧ V.atPair w j a ∧ V.atPair Dec a u)

/-- The last completed II input is determined by the predecessor of the
history length. The empty history receives the empty value. -/
theorem history_decoder_prev (dm : V.Map Dec A B)
    (lm : V.Map L H V.omega) (wm : V.Map W H Y)
    (stock : ∀ h, V.mem h H → V.Map (V.app W h) (V.app L h) A) :
    ∃ Prev, V.Map Prev H (V.sUnion (V.pair B (V.singleton V.empty))) ∧
      ∀ h, V.mem h H →
        (V.app L h = V.empty → V.app Prev h = V.empty) ∧
        (V.app L h ≠ V.empty → V.mem (V.app Prev h) B) ∧
        ∀ j, V.mem j (V.app L h) → V.app L h = V.succ j →
          V.app Prev h = V.app Dec (V.app (V.app W h) j) := by
  let B' := V.sUnion (V.pair B (V.singleton V.empty))
  have zero : V.mem V.empty B' := (V.laws.union_spec _ _).mpr
    ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  have inc : V.sub B B' := fun _ h => (V.laws.union_spec _ _).mpr
    ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
  obtain ⟨Prev,rel⟩ := V.relate H B' (push Dec (push V.omega (push V.empty (push L (V.env W)))))
    (fun s => ReadPrevious V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold ReadPrevious; sets16410)
  change V.Rel H B' Prev (ReadPrevious V Dec V.omega V.empty L W) at rel
  obtain ⟨pm,read⟩ := rel.map (by
    intro h hh
    obtain ⟨nw,ln⟩ := lm.2 _ hh
    have ww := (wm.2 _ hh).2
    rcases V.pred _ nw with nz|⟨j,jw,nj⟩
    · refine ⟨_,zero,⟨_,_,ln,ww,.inl ⟨nz,rfl⟩⟩,?_⟩
      rintro b _ ⟨n,_,ln',_,⟨_,bz⟩|⟨k,_,_,nk,_⟩⟩
      · exact bz
      exact (V.succ_ne k (nk.symm.trans ((map_at lm ln').symm.trans nz))).elim
    · have jn : V.mem j (V.app L h) := nj.symm ▸ (V.mem_succ _ _).mpr (.inr rfl)
      obtain ⟨aa,ja⟩ := (stock h hh).2 _ jn
      obtain ⟨bb,ab⟩ := dm.2 _ aa
      refine ⟨_,inc _ bb,⟨_,_,ln,ww,.inr ⟨_,_,jw,nj,ja,ab⟩⟩,?_⟩
      rintro b _ ⟨n,w,ln',ww',⟨nz,_⟩|⟨k,a,kw,nk,ka,kb⟩⟩
      · exact (V.succ_ne j (nj.symm.trans ((map_at lm ln').trans nz))).elim
      have jk := V.succ_inj jw kw (nj.symm.trans ((map_at lm ln').trans nk))
      rw [←jk,←map_at wm ww'] at ka
      rw [←map_at (stock h hh) ka] at kb
      exact (map_at dm kb).symm)
  refine ⟨Prev,pm,?_⟩
  intro h hh
  obtain ⟨n,w,ln,ww,val⟩ := read _ hh
  rw [←map_at lm ln,←map_at wm ww] at val
  rcases val with ⟨nz,bz⟩|⟨j,a,jw,nj,ja,ab⟩
  · exact ⟨fun _ => bz,fun ne => (ne nz).elim,fun j _ nj => (V.succ_ne j (nj.symm.trans nz)).elim⟩
  refine ⟨fun nz => (V.succ_ne _ (nj.symm.trans nz)).elim,fun _ => (pair_domain dm ab).2,?_⟩
  intro k kn nk
  have kw := V.omega_ord.1 _ (lm.2 _ hh).1 _ kn
  rw [V.succ_inj kw jw (nk.symm.trans nj),map_at (stock h hh) ja]
  exact (map_at dm ab).symm

end IU13B1.NativeGstar
