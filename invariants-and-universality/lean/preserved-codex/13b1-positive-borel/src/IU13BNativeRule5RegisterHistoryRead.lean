import IU13BNativeRule5RegisterHistoryNode

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.HistoryMark
variable {V : ZFCModel.{0}}

/-- A sufficient rank estimate on the original packed witness.
Only the range of the finite g has to be bounded. -/
theorem pack_node_rank {δ W n l r b u p g Γ : V.obj}
    (inc : Inaccessible V δ) (lev : levels V δ W) (nw : V.mem n V.omega)
    (ls : V.sub l n) (rs : V.sub r n) (bs : V.sub b n)
    (us : V.sub u n) (ps : V.sub p n)
    (gm : V.Map g n Γ) (bound : V.mem Γ (V.app W δ)) :
    V.mem (PackNode V n l r b u p g) (V.app W δ) := by
  have pair {x y : V.obj} (xx : V.mem x (V.app W δ)) (yy : V.mem y (V.app W δ)) :=
    rank_limit_closed_ordered lev inc.1.1 (inaccessible_no_last_rank inc) xx yy
  have nd := lev.trans inc.1.1 (at_top _ _) _ (rank_omega_mem inc lev) _ nw
  have sub {x : V.obj} (xs : V.sub x n) := rank_subset_mem lev nd xs
  exact pair (pair (pair nd (pair (sub ps) (rank_map_mem inc lev nd bound gm)))
    (pair nd (pair (sub ps) (sub us)))) (pair (sub ls) (pair (sub rs) (sub bs)))

/-- Full stock of partial name dictionaries over internal natural
operands. In particular it contains every singleton dictionary. -/
theorem history_name_stock (V : ZFCModel.{0}) (Pool : V.obj) :
    ∃ Names, (∀ m, V.mem m Names ↔ ∃ D, V.sub D V.omega ∧ V.Map m D Pool) ∧
      ∀ z a, V.mem z V.omega → V.mem a Pool → V.mem (names V z a) Names := by
  obtain ⟨P,p⟩ := V.cartesian V.omega Pool
  obtain ⟨N,spec⟩ := V.cut (V.power P) (push V.omega (V.env Pool))
    (fun q => ∃ D, V.sub D (q 1) ∧ V.Map (q 0) D (q 2)) (by sets16410)
  have read (m) : V.mem m N ↔ ∃ D, V.sub D V.omega ∧ V.Map m D Pool := by
    refine (spec _).trans ⟨And.right,?_⟩
    rintro ⟨D,ds,mm⟩
    refine ⟨(V.laws.power_spec _ _).mpr ?_,D,ds,mm⟩
    intro x xm
    obtain ⟨i,id,rfl⟩ := mm.1 _ xm
    exact (p _).mpr ⟨i,_,ds _ id,(mm.2 _ id).1,rfl⟩
  refine ⟨N,read,?_⟩
  intro z a zw ap
  apply (read _).mpr
  refine ⟨V.singleton z,?_,name_map ap⟩
  intro x xz
  have e : x = z := ((V.laws.pair_spec _ _ _).mp xz).elim id id
  exact e.symm ▸ zw

/-- Node marking uses the selected upper assignment h and its own
truth table S. The lower bound is determined before selecting τ.
The syntax hypotheses are parser and Tarski rows independent of the
selected node and payload. -/
theorem selected_history_mark
    {δ W Pool Raw Names Codes Free F Requests Marks T Clock K Tree c z j
      n l r b u p g v k t s xs len U h E D
      EL ER ML MR Mk Par Var Global Fl Bdy LF BF A L R Q H S : V.obj}
    (inc : Inaccessible V δ) (lev : levels V δ W)
    (vd : V.mem v (V.app W δ)) (pool : V.sub (V.app W δ) Pool)
    (prod : V.Product Raw Names Codes)
    (dict : ∀ z a, V.mem z V.omega → V.mem a Pool → V.mem (names V z a) Names)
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
    (cr : V.mem c Raw) (zw : V.mem z V.omega)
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
  have mn := dict z a zw (pool a ad)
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

/-- Use the very token fixed by the selected full bank cut. -/
theorem selected_payload_mark
    {B C S h Free k Payload u Marks s t mark Tree v : V.obj}
    (marked : V.atPair Marks (V.ordered s t) mark)
    (free : Rule5FreeInPrefix V Free mark (V.succ (V.succ k)))
    (read : V.atPair S mark h ↔ V.mem (V.ordered v (V.ordered k t)) Tree)
    (node : V.mem (V.ordered v (V.ordered k t)) Tree)
    (reg : V.mem mark C) (truth : typeTruth V C S h B)
    (cut : ∀ p, V.mem p (V.app Payload u) ↔
      V.mem p B ∧ Rule5FreeInPrefix V Free p (V.succ (V.succ k))) :
    ActualPayloadNode V Payload Marks u s t :=
  ⟨mark,marked,(cut _).mpr ⟨(truth _).mpr ⟨reg,read.mpr node⟩,free⟩⟩

end IU13B1.RankClock.Rule5.HistoryMark
