import IU13BNativeMSSupportOrder

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem model_mem_asymmetric {a b : M.obj} (ab : M.mem a b) : ¬M.mem b a := by
  intro ba
  let P := M.pair a b
  have aP : M.mem a P := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have bP : M.mem b P := (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨x,xP,least⟩ := M.laws.foundation _ (nonempty_set aP)
  rcases (M.laws.pair_spec _ _ _).mp xP with rfl|rfl
  · exact least _ ba bP
  · exact least _ ab aP

theorem support_ordinal_ultrapower {k B U α : M.obj}
    (hk : M.Ordinal k) (hω : M.mem M.omega k) (ord : M.Ordinal α)
    (fil : PowerFilter M B U) (dec : PowerDecision M B U) (complete : CompleteOn M k U)
    (scope : ∀ A, M.mem A U → M.sub A B) :
    ∃ F T G, (∀ f, M.mem f F ↔ M.Map f B α) ∧ M.Ordinal T ∧
      M.Map G F T ∧ M.Onto G F T ∧
      (∀ f g, M.mem f F → M.mem g F →
        (M.mem (M.app G f) (M.app G g) ↔ MeasureLess M U f g)) ∧
      (∀ f g, M.mem f F → M.mem g F →
        (M.app G f = M.app G g ↔ MeasureEq M U f g)) := by
  obtain ⟨F,fs⟩ := M.map_space B α
  have maps f (hf : M.mem f F) := (fs f).mp hf
  obtain ⟨R,r⟩ := support_less_object scope maps
  have wf := support_less_internal_wf fil complete scope hω maps r
  obtain ⟨T,G,c,onto⟩ := actual_internal_collapse_total wf
  have gm := c.2.1.map
  have strict f g (fF : M.mem f F) (gF : M.mem g F) (fg : MeasureLess M U f g) :
      M.mem (M.app G f) (M.app G g) :=
    (c.2.2.2 _ _ (gm.2 _ gF).2 _).mpr ⟨f,fF,(r.2 _ _ fF gF).mpr fg,(gm.2 _ fF).2⟩
  have rank_eq f g (fF : M.mem f F) (gF : M.mem g F) (e : MeasureEq M U f g) :
      M.app G f = M.app G g := by
    have re z (zF : M.mem z F) : M.atPair R z f ↔ M.atPair R z g := by
      have resp {x y} (h : MeasureEq M U x y) (l : MeasureLess M U z x) : MeasureLess M U z y :=
        largePred_mono (support_large_both hk hω complete l h) (fun a p => p.2 ▸ p.1)
      exact ⟨fun l => (r.2 _ _ zF gF).mpr (resp e ((r.2 _ _ zF fF).mp l)),
        fun l => (r.2 _ _ zF fF).mpr (resp (largePred_mono e (fun _ p => p.symm)) ((r.2 _ _ zF gF).mp l))⟩
    apply M.laws.ext
    intro x
    exact (c.2.2.2 _ _ (gm.2 _ fF).2 _).trans
      ((exists_congr (fun z => and_congr_right fun zF => and_congr_left' (re _ zF))).trans
        (c.2.2.2 _ _ (gm.2 _ gF).2 _).symm)
  have compare f g (fF : M.mem f F) (gF : M.mem g F) :=
    support_measure_compare hk hω ord dec complete scope (maps _ fF) (maps _ gF)
  have lt f g (fF : M.mem f F) (gF : M.mem g F) :
      M.mem (M.app G f) (M.app G g) ↔ MeasureLess M U f g := by
    refine ⟨fun r => ?_,strict _ _ fF gF⟩
    rcases compare _ _ fF gF with e|l|l
    · exact (not_self M _ ((rank_eq _ _ fF gF e) ▸ r)).elim
    · exact l
    · exact (model_mem_asymmetric r (strict _ _ gF fF l)).elim
  have transitive : M.isTrans T := by
    intro x xT y yx
    obtain ⟨f,fF,rfl⟩ := onto _ xT
    obtain ⟨a,aF,_,ga⟩ := (c.2.2.2 _ _ (gm.2 _ fF).2 _).mp yx
    exact (map_at gm ga) ▸ (gm.2 _ aF).1
  refine ⟨F,T,G,fs,⟨transitive,?_,?_⟩,gm,onto,lt,fun f g fF gF => ?_⟩
  · intro x xT y yx z zy
    obtain ⟨f,fF,rfl⟩ := onto _ xT
    have yT := transitive _ xT _ yx
    obtain ⟨g,gF,rfl⟩ := onto _ yT
    obtain ⟨a,aF,rfl⟩ := onto _ (transitive _ yT _ zy)
    have e := (lt _ _ aF gF).mp zy
    have e' := (lt _ _ gF fF).mp yx
    obtain ⟨Z,hZ,p⟩ := support_large_both hk hω complete e e'
    exact strict _ _ aF fF ⟨Z,hZ,fun b hb =>
      ord.2.1 _ ((maps _ fF).2 _ (scope _ hZ _ hb)).1 _ (p _ hb).2 _ (p _ hb).1⟩
  · intro x y xT yT
    obtain ⟨f,fF,rfl⟩ := onto _ xT
    obtain ⟨g,gF,rfl⟩ := onto _ yT
    exact (compare _ _ fF gF).elim (fun e => .inl (rank_eq _ _ fF gF e))
      (fun L => L.elim (fun e => .inr (.inl (strict _ _ fF gF e)))
        (fun e => .inr (.inr (strict _ _ gF fF e))))
  · refine ⟨fun eq => ?_,rank_eq _ _ fF gF⟩
    rcases compare _ _ fF gF with e|e|e
    · exact e
    · exact (not_self M _ (eq ▸ strict _ _ fF gF e)).elim
    · exact (not_self M _ (eq.symm ▸ strict _ _ gF fF e)).elim

end IU13B1.Large
