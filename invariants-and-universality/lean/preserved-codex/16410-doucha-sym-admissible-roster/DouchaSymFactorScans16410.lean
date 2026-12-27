import DouchaSymRowRoster16410
import DouchaFactorProductCut16410

/-! Literal factor words and original cost tape indexed by the
actual increasing finite bank. Both selected scans are actual model maps. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 47000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem select_roster_word {n A m f w U F : M.obj}
    (I : M.Map f m A) (W : M.Map w n U)
    (hit : ∀ j, M.mem j m → M.mem (M.app f j) n ∧ M.mem (M.app w (M.app f j)) F) :
    ∃ v, M.Map v m F ∧ ∀ j, M.mem j m → M.app v j = M.app w (M.app f j) := by
  obtain ⟨v,R⟩ := M.relate m F (push f (M.env w))
    (fun e => ∃ i, M.atPair (e 2) (e 0) i ∧ M.atPair (e 3) i (e 1)) (by sets16410)
  change M.Rel m F v (fun j z => ∃ i, M.atPair f j i ∧ M.atPair w i z) at R
  obtain ⟨V,H⟩ := R.map (fun j hj => by
    have jn := hit j hj
    refine ⟨_,jn.2,⟨_,(I.2 _ hj).2,(W.2 _ jn.1).2⟩,?_⟩
    rintro y _ ⟨i,readI,readY⟩
    rw [map_at I readI]
    exact (map_at W readY).symm)
  refine ⟨v,V,?_⟩
  intro j jm
  obtain ⟨i,readI,readY⟩ := H j jm
  exact (map_at W readY).symm.trans (congrArg (M.app w) (map_at I readI)).symm

structure SelectedFactorScans (M : ZFCModel.{0}) (F : GroupCode M)
    (d Q m ranks l r costs l' r' c p q totals : M.obj) : Prop where
  leftMap : M.Map l' m F.carrier
  rightMap : M.Map r' m F.carrier
  costMap : M.Map c m Q
  leftRead : ∀ j, M.mem j m → M.app l' j = M.app l (M.app ranks j)
  rightRead : ∀ j, M.mem j m → M.app r' j = M.app r (M.app ranks j)
  costRead : ∀ j, M.mem j m → M.app c j = M.app costs (M.app ranks j)
  leftScan : WordScan F l' m p
  rightScan : WordScan F r' m q
  budget : BudgetTape M c m Q totals
  rowCuts : ∀ i, M.mem i m → SameFactorCut M F d (M.app l' i) (M.app r' i) (M.app c i)
  prefixCut : ∀ j, M.mem j (M.succ m) → RawAccumulatedCut M d M.empty M.one M.omega j
    (M.app p j) (M.app q j) (M.app totals j)

theorem selected_factor_scans {F U : GroupCode M}
    {d Q n m A ranks l r costs : M.obj}
    (Metric : MetricCuts F d)
    (bound : M.Product M.omega M.omega Q)
    (hm : M.mem m M.omega) (I : M.Map ranks m A)
    (W : M.Map l n U.carrier) (Z : M.Map r n U.carrier) (C : M.Map costs n Q)
    (included : M.sub A n)
    (rows : ∀ i, M.mem i A → SameFactorCut M F d (M.app l i) (M.app r i) (M.app costs i)) :
    ∃ l' r' c p q totals, SelectedFactorScans M F d Q m ranks l r costs l' r' c p q totals := by
  have selected (j : M.obj) (hj : M.mem j m) :
      M.mem (M.app ranks j) n ∧ SameFactorCut M F d (M.app l (M.app ranks j))
        (M.app r (M.app ranks j)) (M.app costs (M.app ranks j)) :=
    ⟨included _ (I.2 _ hj).1,rows _ (I.2 _ hj).1⟩
  have left (j : M.obj) (hj : M.mem j m) :
      M.mem (M.app ranks j) n ∧ M.mem (M.app l (M.app ranks j)) F.carrier := by
    obtain ⟨jn,_,_,h,_,_⟩ := selected j hj
    exact ⟨jn,h⟩
  have right (j : M.obj) (hj : M.mem j m) :
      M.mem (M.app ranks j) n ∧ M.mem (M.app r (M.app ranks j)) F.carrier := by
    obtain ⟨jn,_,_,_,h,_⟩ := selected j hj
    exact ⟨jn,h⟩
  obtain ⟨l',L',lr⟩ := select_roster_word I W left
  obtain ⟨r',R',rr⟩ := select_roster_word I Z right
  obtain ⟨c,C',cr⟩ := select_roster_word I C (fun j hj =>
    ⟨(selected j hj).1,(C.2 _ (selected j hj).1).1⟩)
  have cuts (j : M.obj) (hj : M.mem j m) :
      SameFactorCut M F d (M.app l' j) (M.app r' j) (M.app c j) := by
    rw [lr j hj,rr j hj,cr j hj]
    exact (selected j hj).2
  obtain ⟨p,P⟩ := word_scan_exists F hm L'
  obtain ⟨q,S⟩ := word_scan_exists F hm R'
  obtain ⟨totals,T⟩ := budget_tape_exists hm bound C' (fun j hj => by
    obtain ⟨u,eq,_,_,_⟩ := cuts _ hj
    exact eq.symm ▸ positive_code u)
  exact ⟨l',r',c,p,q,totals,L',R',C',lr,rr,cr,P,S,T,cuts,
    factor_cut_prefix_budget Metric hm L' R' P S T cuts⟩

/-- One actual same-factor arm, never a cast of the full ambient product
into a factor. The selected row tape is literally the original cost graph
read at the increasing rank positions. -/
theorem symmetrization_factor_roster {B L R U : GroupCode M}
    {d e Q n flags costs N space parent depth paths lo hi x y l r p q val t : M.obj}
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hn : M.mem n M.omega) (tN : M.mem t N)
    (Qprod : M.Product M.omega M.omega Q) (C : M.Map costs n Q)
    (D : SlimStepState M B L R U d e n flags costs N space parent depth paths lo hi x y l r p q val)
    (simple : ∀ i, M.mem i n → M.mem (M.app r i) B.carrier → M.app r i = U.id)
    (overlap : ∀ w, M.mem w L.carrier → M.mem w R.carrier → M.mem w B.carrier) :
    ∃ A m ranks, SymRowRoster M U n N depth paths lo hi r t A m ranks ∧
      ((∃ l' r' c p' q' b, SelectedFactorScans M L d Q m ranks l r costs l' r' c p' q' b) ∨
       (∃ l' r' c p' q' b, SelectedFactorScans M R e Q m ranks l r costs l' r' c p' q' b)) := by
  obtain ⟨A,m,ranks,bank⟩ := sym_row_roster hn D.tree tN D.rightWord
  have within : M.sub A n := fun i h => ((bank.read i).mp h).1
  refine ⟨A,m,ranks,bank,?_⟩
  rcases selected_rows_one_factor D simple overlap tN with left|right
  · exact .inl (selected_factor_scans DL Qprod bank.rank.length bank.rank.map D.leftWord D.rightWord C within
      (fun i hi => by obtain ⟨hi,res,nz⟩ := (bank.read i).mp hi; exact left i hi res nz))
  · exact .inr (selected_factor_scans DR Qprod bank.rank.length bank.rank.map D.leftWord D.rightWord C within
      (fun i hi => by obtain ⟨hi,res,nz⟩ := (bank.read i).mp hi; exact right i hi res nz))

end IU16410.DouchaMixed
