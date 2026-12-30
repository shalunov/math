import SharpActualEMSilverWindow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P J : V.obj → Prop}
  {A b d n r L Y Z i F a : V.obj}

/-- Restrict a single already chosen comparison to an internal prefix.
In particular an omega-length comparison works for all internal naturals. -/
theorem SharpEMJointWindow.restrict (win : SharpEMJointWindow V A P J b d r L Y Z i F a)
    (nd : V.sub n d) :
    ∃ Q, SharpEMJointWindow V A P J b n r L Y Q i F a ∧
      ∀ h, V.mem h n → V.app Q h = V.app Z h := by
  obtain ⟨Q,qm,same⟩ := sharp_restrict_assignment win.fixedMap nd
  have eq (h) (hn : V.mem h n) : V.app Q h = V.app Z h :=
    map_at qm ((same _ _ hn).mp (win.fixedMap.2 _ (nd _ hn)).2)
  refine ⟨Q,⟨win.large,win.anchor,win.moving,qm,?_,?_,win.top,win.capMap,win.caps,win.ordered,?_⟩,eq⟩
  · intro l ln
    rw [eq _ ln]
    exact win.fixed _ (nd _ ln)
  · intro l m ln mn lm
    rw [eq _ ln,eq _ mn]
    exact win.increasing _ _ (nd _ ln) (nd _ mn) lm
  intro x y xy yy j U O C E S jj ij f g h gm hm mv
  apply win.change _ _ xy yy _ _ _ _ _ _ jj ij f g h gm hm
  intro k kw
  rcases mv _ kw with ⟨e,aa|ab|⟨l,ln,hl⟩⟩|chg
  · exact .inl ⟨e,.inl aa⟩
  · exact .inl ⟨e,.inr (.inl ab)⟩
  · exact .inl ⟨e,.inr (.inr ⟨l,nd _ ln,hl.trans (eq _ ln)⟩)⟩
  exact .inr chg

theorem sharp_actual_em_window_enumerate (V : ZFCModel.{0}) :
    ∃ L, ∀ Y i, V.Ordinal i → V.sub Y i → (¬ V.AtMost Y L) →
      ∀ n, V.mem n V.omega →
      ∃ M, V.Map M (V.succ (V.succ n)) Y ∧
        ∀ l m, V.mem l (V.succ (V.succ n)) → V.mem m (V.succ (V.succ n)) →
          V.mem l m → V.mem (V.app M l) (V.app M m) := by
  obtain ⟨L,sp⟩ := sharp_actual_em_split V.omega_ord V.omega_ord
  refine ⟨L,fun Y i oi yi large n nw => ?_⟩
  obtain ⟨_,F,_,_,fm,asc,_⟩ := sp Y i oi yi large
  have sub := V.omega_ord.1 _ (V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ nw))
  obtain ⟨M,mm,agree⟩ := sharp_restrict_assignment fm sub
  have eq (l) (h : V.mem l (V.succ (V.succ n))) : V.app M l = V.app F l :=
    map_at mm ((agree _ _ h).mp (fm.2 _ (sub _ h)).2)
  refine ⟨M,mm,fun l m ll mm' lt => ?_⟩
  rw [eq _ ll,eq _ mm']
  exact asc _ _ (sub _ ll) (sub _ mm') lt
end IU13B2.Dyadic.InternalTree.Loom
