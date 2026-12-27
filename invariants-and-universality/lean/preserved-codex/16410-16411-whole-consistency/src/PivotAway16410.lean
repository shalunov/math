import SignedGraevCuts16410

/-! A pivot can always be taken away from a prescribed nonidentity
right entry. Work on the selected factor scan from the actual tree. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 29000000
set_option maxRecDepth 17000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem literal_unit {F U : GroupCode M} {f : M.obj} (I : LiteralInclusion F U f) :
    F.id = U.id := (I.read _ F.unit_mem).symm.trans I.embed.1.2.1

theorem nat_first {n i : M.obj} (hn : M.mem n M.omega) (hi : M.mem i n) :
    M.mem M.empty n :=
  ((M.mem_succ _ _).mp (budget_zero_in_prefix hn)).resolve_right
    (fun eq => M.laws.empty_spec i (eq.symm ▸ hi))

theorem alternate_pivot {F U : GroupCode M}
    {f d Q n m N depth paths lo hi A ranks l r costs t j l' r' c p q os : M.obj}
    (IF : LiteralInclusion F U f) (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F d Q n m ranks l r costs l' r' c p q os) (hj : M.mem j A) :
    ∃ i, M.mem i m ∧ M.app ranks i ≠ j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,im,_⟩ := bank.rank.onto _ hj
  have z := nat_first bank.rank.length im
  have same (k) (km : M.mem k m) : M.app ranks k = j :=
    Classical.byContradiction (fun ne => no ⟨k,km,ne⟩)
  have one : m = M.one := by
    apply M.laws.ext
    intro k
    constructor
    · intro km
      have e : k = M.empty := by
        apply Classical.byContradiction
        intro ne
        have b := ((M.mem_succ _ _).mp (budget_zero_in_prefix (M.omega_ord.1 _ bank.rank.length _ km))).resolve_right
          (Ne.symm ne)
        have lt := (bank.order _ _ z km).mp b
        rw [same _ z,same _ km] at lt
        exact not_self M _ lt
      exact (M.mem_succ _ _).mpr (.inr e)
    intro km
    exact (((M.mem_succ _ _).mp km).resolve_left (M.laws.empty_spec k)).symm ▸ z
  have prod := S.factor.rightScan.step _ z
  rw [S.factor.rightScan.start] at prod
  have eq : M.app q m = M.app r j := by
    calc
      M.app q m = M.app q (M.succ M.empty) := congrArg (M.app q) one
      _ = M.app r' M.empty := prod.trans (F.unit_law _ (S.factor.rightMap.2 _ z).1).1
      _ = M.app r j := (S.factor.rightRead _ z).trans (congrArg (M.app r) (same _ z))
  exact ((bank.read j).mp hj).2.2 (eq.symm.trans (S.unit.trans (literal_unit IF)))

theorem pivot_away_in_factor {B L R F U : GroupCode M}
    {f g d e df n m Q N space parent depth paths lo hi val x y l r p q costs old t A ranks l' r' c p' q' os j : M.obj}
    (IB : LiteralInclusion B U f) (IF : LiteralInclusion F U g)
    (Metric : MetricCuts F df) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (tN : M.mem t N)
    (M0 : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs old)
    (simple : LocalSimpleAt M B.carrier U.id r N depth paths lo hi t)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier)
    (side : (F = L ∧ df = d) ∨ (F = R ∧ df = e))
    (bank : SymRowRoster M U n N depth paths lo hi r t A m ranks)
    (S : SignedSymNodeScans M F df Q n m ranks l r costs l' r' c p' q' os)
    (hj : M.mem j A) :
    ∃ a : Radius M, M.app old n = M.ordered a.num a.den ∧
      ∀ b : Radius M, a.le b → ¬b.le a →
        ∃ pat ps charge totals, PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y
          l pat p ps charge totals ∧ M.app pat j = M.app l j ∧
          Terminal M M.omega M.empty M.one n totals b.num b.den := by
  obtain ⟨i,im,ne⟩ := alternate_pivot IF bank S hj
  obtain ⟨_,a,_,eq,_,splice⟩ := narrow_selected_certified_advance IB IF Metric Qprod hn tN im
    M0 simple overlap side bank S
  refine ⟨a,eq,?_⟩
  intro b le lt
  obtain ⟨_,_,_,_,_,_,_,_,pat,ps,_,charge,totals,next,_,_,_,rows,cost,_⟩ := splice b le lt
  exact ⟨pat,ps,charge,totals,next,rows.otherSelected j ((bank.read j).mp hj).1 hj (Ne.symm ne),cost.terminal⟩

theorem pivot_away {B L R U : GroupCode M}
    {f g h d e n Q N space parent depth paths lo hi val x y l r p q costs old j : M.obj}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega)
    (S : PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs old)
    (simple : ∀ i, M.mem i n → M.mem (M.app r i) B.carrier → M.app r i = U.id)
    (overlap : ∀ a, M.mem a L.carrier → M.mem a R.carrier → M.mem a B.carrier)
    (hj : M.mem j n) (ne : M.app r j ≠ U.id) :
    ∃ a : Radius M, M.app old n = M.ordered a.num a.den ∧
      ∀ b : Radius M, a.le b → ¬b.le a →
        ∃ pat ps charge totals, PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y
          l pat p ps charge totals ∧ M.app pat j = M.app l j ∧
          Terminal M M.omega M.empty M.one n totals b.num b.den := by
  obtain ⟨t,tn,res,_⟩ := unique_residue_of_row S.tree S.geometry hj
  have simpT : LocalSimpleAt M B.carrier U.id r N depth paths lo hi t :=
    fun i hi => simple _ (insertion_residue_row hn S.tree tn hi)
  obtain ⟨_,_,_,bank,arms⟩ := narrow_signed_node_scans IB IL IR DL DR Qprod hn tn S simpT overlap
  have active := (bank.read j).mpr ⟨hj,res,ne⟩
  rcases arms with ⟨_,_,_,_,_,_,arm⟩|⟨_,_,_,_,_,_,arm⟩
  · exact pivot_away_in_factor IB IL DL Qprod hn tn S simpT overlap (.inl ⟨rfl,rfl⟩) bank arm active
  exact pivot_away_in_factor IB IR DR Qprod hn tn S simpT overlap (.inr ⟨rfl,rfl⟩) bank arm active
end IU16410.DouchaMixed
