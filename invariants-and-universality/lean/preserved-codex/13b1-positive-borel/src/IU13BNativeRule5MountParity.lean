import IU13BNativeRule5MountBook

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom IU13B1.RankClock

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}} {d : M.obj}

/- Verbatim from IU13BNativeGStarBinaryTape, compared in mount/ingress/parity.tsv. -/
theorem GStarBinaryClock.slots_distinct (h : GStarBinaryClock M d) :
    (∀ i j, M.mem i M.omega → M.mem j M.omega → M.app d i = M.app d j → i = j) ∧
    ∀ i j, M.mem i M.omega → M.mem j M.omega → M.app d i ≠ M.succ (M.app d j) := by
  have short (i j : M.obj) (ji : M.mem (M.succ (M.app d i)) (M.app d j))
      (jw : M.mem j M.omega) : M.mem (M.app d i) (M.app d j) :=
    M.omega_ord.2.1 _ (h.1.2 _ jw).1 _ ji _ ((M.mem_succ _ _).mpr (.inr rfl))
  constructor
  · intro i j iw jw eq
    rcases M.omega_ord.2.2 _ _ iw jw with rfl|lt|lt
    · rfl
    · have b := short i j (h.2.2.2.1 _ _ iw jw lt) jw
      exact (not_self M _ (eq ▸ b)).elim
    · have b := short j i (h.2.2.2.1 _ _ jw iw lt) iw
      exact (not_self M _ (eq.symm ▸ b)).elim
  · intro i j iw jw eq
    rcases M.omega_ord.2.2 _ _ iw jw with rfl|lt|lt
    · have p : M.mem (M.app d i) (M.succ (M.app d i)) := (M.mem_succ _ _).mpr (.inr rfl)
      rw [←eq] at p
      exact not_self M _ p
    · have p := short i j (h.2.2.2.1 _ _ iw jw lt) jw
      rw [eq] at p
      have mem : M.mem (M.app d j) (M.succ (M.app d j)) := (M.mem_succ _ _).mpr (.inr rfl)
      exact not_self M _ (M.omega_ord.2.1 _ (h.1.2 _ jw).1 _ p _ mem)
    · exact not_self M _ (eq ▸ h.2.2.2.1 _ _ jw iw lt)

namespace Rule5Mount
variable {V : ZFCModel.{0}} {b : GStarAtoms V}
    {T Clock Codes Marks Raw F EL ER ML MR Mk Var Global Fl Bdy EncName Payload : V.obj}

/-- Every natural word accepted by a literal node mark has clocked
length. No functionality assumption on the mark relation is needed. -/
theorem original_mark_length
    (clk : GStarBinaryClock V Clock)
    (reg : Rule5.Scope.NodeRegistration V T Clock Codes Marks Raw F EL ER ML MR Mk Var Global Fl Bdy EncName)
    {s t k mark : V.obj} (tm : V.Map t k V.omega)
    (hit : V.atPair Marks (V.ordered s t) mark) :
    ∃ m, V.mem m V.omega ∧ k = V.app Clock m := by
  obtain ⟨Requests,c,z,_,_,_,_,_,rel,_⟩ := reg
  obtain ⟨_,_,rq,mc,e⟩ := rel.1 _ hit
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  obtain ⟨_,_,m,k',_,_,_,_,_,_,_,_,_,_,_,key,mw,tick,_,tm',_⟩ :=
    (rel.2 _ _ rq mc).mp hit
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) key
  have same : k = k' := V.laws.ext _ _ fun _ =>
    ⟨fun h => (pair_domain tm' (tm.2 _ h).2).1,
      fun h => (pair_domain tm (tm'.2 _ h).2).1⟩
  exact ⟨m,mw,same.trans (map_at clk.1 tick).symm⟩

theorem original_ii_clocked
    (clk : GStarBinaryClock V Clock)
    (reg : Rule5.Scope.NodeRegistration V T Clock Codes Marks Raw F EL ER ML MR Mk Var Global Fl Bdy EncName)
    (auth : ∀ u s t, b.node u s t ↔ ActualPayloadNode V Payload Marks u s t)
    {r : GStarRound V} {rankX prev lens words subtypes xs : V.obj}
    (legal : GStarII b r rankX prev lens words subtypes xs) :
    ∃ m, V.mem m V.omega ∧ r.k = V.app Clock m := by
  obtain ⟨_,_,tm,_,_,_,_,_,_,node,_⟩ := legal
  obtain ⟨_,hit,_⟩ := (auth _ _ _).mp node
  exact original_mark_length clk reg tm hit

/-- The unextended node registry rules out a successor word length
between any two legal II records, even on different histories. -/
theorem original_ii_no_successor
    (clk : GStarBinaryClock V Clock)
    (reg : Rule5.Scope.NodeRegistration V T Clock Codes Marks Raw F EL ER ML MR Mk Var Global Fl Bdy EncName)
    (auth : ∀ u s t, b.node u s t ↔ ActualPayloadNode V Payload Marks u s t)
    {r r' : GStarRound V}
    {rankX prev lens words subtypes xs rankX' prev' lens' words' subtypes' xs' : V.obj}
    (legal : GStarII b r rankX prev lens words subtypes xs)
    (next : GStarII b r' rankX' prev' lens' words' subtypes' xs') :
    r'.k ≠ V.succ r.k := by
  obtain ⟨m,mw,e⟩ := original_ii_clocked clk reg auth legal
  obtain ⟨j,jw,f⟩ := original_ii_clocked clk reg auth next
  rw [e,f]
  exact clk.slots_distinct.2 j m jw mw

end Rule5Mount
end IU13B1.NativeGstar
