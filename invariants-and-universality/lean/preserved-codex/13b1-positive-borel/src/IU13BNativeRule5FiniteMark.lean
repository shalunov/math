import IU13BNativeRule5RegisterHistoryNode

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.HistoryMark
variable {V : ZFCModel.{0}}

/-- Node marking uses the selected upper assignment h and its own
truth table S. The lower bound is determined before selecting τ.
The syntax hypotheses are parser and Tarski rows independent of the
selected node and payload. -/
theorem selected_finite_mark
    {δ W Pool Raw Names Codes Free F Requests Marks T Clock K Tree c z j
      n l r b u p g v k t s xs len U h E D
      EL ER ML MR Mk Par Var Global Fl Bdy LF BF A L R Q H S : V.obj}
    (inc : Inaccessible V δ) (lev : levels V δ W)
    (vd : V.mem v (V.app W δ)) (pool : V.sub (V.app W δ) Pool)
    (prod : V.Product Raw Names Codes)
    (dict : ∀ a, V.mem a Pool → V.mem (names V z a) Names)
    (freeLift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (req : ∀ s t k, V.mem k V.omega → V.Map s k V.two → V.Map t k V.omega →
      V.mem (V.ordered s t) Requests)
    (reg : V.Rel Requests Codes Marks (MarkAt V V.omega V.two V.one T Clock c z))
    (clk : GStarBinaryClock V Clock) (nw : V.mem n V.omega)
    (step : k = V.app Clock n) (eq : v = PackNode V n l r b u p g)
    (vt : V.mem v T) (tk : V.atPair K v (V.app Clock n))
    (padded : ∀ p, V.mem p Tree ↔ VacuousNode V T K p)
    (tm : V.Map t k V.omega) (xm : V.Map xs len V.two) (sm : V.Map s k V.two)
    (vis : V.sub s xs)
    (bits : ∀ i, V.mem i n →
      (V.app xs (V.app Clock i) = V.one ↔ V.mem i l) ∧
      (V.app xs (V.succ (V.app Clock i)) = V.one ↔ V.mem i r))
    (gm : V.Map h V.omega U) (head : V.atPair h V.empty Tree)
    (env : ∀ h, V.mem h E ↔ V.Map h V.omega U)
    (nodes : V.Product Codes E D)
    (leftEdges : V.Rel Codes Codes LF (frozenPacketEdge V Fl))
    (bodyEdges : V.Rel Codes Codes BF (frozenPacketEdge V Bdy))
    (atomic : ∀ p, V.mem p A ↔ V.mem p D ∧ ∃ c name g,
        p = V.ordered (V.ordered c name) g ∧
        globalFrozenAtomic V EL ER ML MR Mk Par Var Global name c g)
    (left : V.Rel D D L (fun p q => ∃ c c' e,
        p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair LF c c'))
    (quant : ∀ p, V.mem p Q ↔ V.mem p D ∧
      (∃ c g b, p = V.ordered c g ∧ V.atPair BF c b))
    (truth : ∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p)
    (cr : V.mem c Raw)
    (free : ∀ i, V.atPair F c i → i = V.empty)
    (noLeft : ∀ i, ¬ V.atPair Fl c i) (noBody : ∀ i, ¬ V.atPair Bdy c i)
    (noEq : ∀ i, ¬ V.atPair EL c i) (noMk : ∀ i, ¬ V.atPair Mk c i)
    (ml : ∀ i, V.atPair ML c i ↔ i = z) (mr : ∀ i, V.atPair MR c i ↔ i = j)
    (reserved : ∀ i, ¬ V.atPair Var z i) (slot : ∀ i, V.atPair Var j i ↔ i = V.empty)
    (fresh : ∀ x, ¬ V.atPair Global z x) (clean : ∀ x, ¬ V.atPair Global j x) :
    ∃ mark ζ, V.atPair Marks (V.ordered s t) mark ∧
      Rule5FreeInPrefix V Free mark (V.succ (V.succ k)) ∧
      (V.atPair S mark h ↔ V.mem (V.ordered v (V.ordered k t)) Tree) ∧
      V.mem (V.ordered v (V.ordered k t)) Tree ∧ V.mem ζ δ ∧
      ∀ τ, V.mem ζ τ → V.mem τ δ → ∀ C,
        (∀ p, V.mem p C ↔ V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W τ) τ p) →
        V.mem mark C := by
  have kw : V.mem k V.omega := step.symm ▸ (clk.1.2 _ nw).1
  let a := V.ordered v (V.ordered k t)
  have kd := lev.trans inc.1.1 (at_top _ _) _ (rank_omega_mem inc lev) _ kw
  have td := rank_map_mem inc lev kd (rank_omega_mem inc lev) tm
  have ad : V.mem a (V.app W δ) :=
    rank_limit_closed_ordered lev inc.1.1 (inaccessible_no_last_rank inc) vd
      (rank_limit_closed_ordered lev inc.1.1 (inaccessible_no_last_rank inc) kd td)
  have mn := dict a (pool a ad)
  have pc := (prod _).mpr ⟨c,names V z a,cr,mn,rfl⟩
  have raw := original_visible_prefix clk nw xm (step ▸ sm) vis bits
  have marked := original_node_mark_read req reg clk nw step raw tm eq vt pc
  have read := (leaf_truth_iff nodes leftEdges bodyEdges atomic left quant truth pc
    ((env _).mpr gm) noLeft noBody).trans
    (atomic_node_iff gm head noEq noMk ml mr reserved slot fresh clean)
  have node := visible_node_in_tree clk nw step vt tk padded tm
  obtain ⟨ζ,zd,scope⟩ := node_threshold inc lev vd kw tm
  refine ⟨code V c z a,ζ,marked,?_,read,node,zd,?_⟩
  · intro i hi
    rw [free _ ((freeLift _ _ cr mn i).mp hi).2]
    have sw := V.laws.infinity.1.2 _ kw
    rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 sw with e|lt|gt
    · exact (V.succ_ne _ e.symm).elim
    · exact (V.mem_succ _ _).mpr (.inl lt)
    · exact (V.laws.empty_spec _ gt).elim
  · intro τ zτ τd C lang
    apply (lang _).mpr
    refine ⟨pc,c,names V z a,rfl,?_⟩
    intro i x ix
    exact .inl ((name_read.mp ix).2.symm ▸ scope τ zτ τd)

end IU13B1.RankClock.Rule5.HistoryMark
