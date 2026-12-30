import IU13B1Elementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- Choose the path inside M from a stock of extendible original positions.
Transitivity is used only between positions in that stock. -/
theorem actual_copied_path_choice {I O : M.obj}
    (sub : M.sub I M.omega) (root : M.mem M.empty I)
    (next : ∀ i, M.mem i I → ∃ j, M.mem j I ∧ M.atPair O i j)
    (trans : ∀ i j k, M.mem i I → M.mem j I → M.mem k I →
      M.atPair O i j → M.atPair O j k → M.atPair O i k) :
    ∃ P, M.Map P M.omega I ∧ M.Map P M.omega M.omega ∧ M.app P M.empty = M.empty ∧
      ∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l) := by
  obtain ⟨R,r⟩ := M.relate I I (M.env O) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change M.Rel I I R (M.atPair O) at r
  obtain ⟨F,fm,fr⟩ := select r next
  obtain ⟨P,pm,run⟩ := M.iterate fm root
  have hop (k : M.obj) (kw : M.mem k M.omega) : M.atPair O (M.app P k) (M.app P (M.succ k)) := by
    rw [M.run_eval fm pm run _ kw]
    exact fr _ (pm.2 _ kw).1
  have legal : ∀ l, M.mem l M.omega → ∀ k x y,
      M.mem k l → M.atPair P k x → M.atPair P l y → M.atPair O x y := by
    refine M.induct (push P (M.env O))
      (fun t => ∀ k x y, M.mem k (t 0) → M.atPair (t 1) k x →
        M.atPair (t 1) (t 0) y → M.atPair (t 2) x y) (by sets16410) ?_ ?_
    · exact fun _ _ _ e _ _ => (M.laws.empty_spec _ e).elim
    · intro l lw ih k x y kl kx ly
      change M.mem k (M.succ l) at kl
      change M.atPair P (M.succ l) y at ly
      change M.atPair P k x at kx
      change M.atPair O x y
      have step := hop _ lw
      rw [map_at pm ly] at step
      rcases (M.mem_succ _ _).mp kl with lt|rfl
      · exact trans _ _ _ (pair_domain pm kx).2 (pm.2 _ lw).1 (pair_domain pm ly).2
          (ih _ _ _ lt kx (pm.2 _ lw).2) step
      · rwa [← map_at pm kx]
  exact ⟨P,pm,⟨pm.1,fun _ h => ⟨sub _ (pm.2 _ h).1,(pm.2 _ h).2⟩⟩,map_at pm run.1,
    fun _ _ lw kl => legal _ lw _ _ _ kl (pm.2 _ (M.omega_ord.1 _ lw _ kl)).2 (pm.2 _ lw).2⟩

/-- Pull back the graph roster along the chosen path by selection in the
original model. -/
theorem actual_path_roster {P I B C : M.obj} (pm : M.Map P M.omega I) (bm : M.Map B I C) :
    ∃ G, M.Map G M.omega C ∧
      ∀ k, M.mem k M.omega → M.app G k = M.app B (M.app P k) := by
  obtain ⟨R,r⟩ := M.relate M.omega C (push P (M.env B))
    (fun s => ∃ i, M.atPair (s 2) (s 0) i ∧ M.atPair (s 3) i (s 1)) (by sets16410)
  change M.Rel M.omega C R (fun k c => ∃ i, M.atPair P k i ∧ M.atPair B i c) at r
  obtain ⟨G,gm,ev⟩ := select r (by
    intro k kw
    have pk := pm.2 _ kw
    exact ⟨_,(bm.2 _ pk.1).1,_,pk.2,(bm.2 _ pk.1).2⟩)
  refine ⟨G,gm,?_⟩
  intro k kw
  obtain ⟨i,ki,ic⟩ := ev _ kw
  exact (map_at bm ic).symm.trans (congrArg (M.app B) (map_at pm ki).symm)

end IU13B2.Dyadic.InternalTree.Loom
