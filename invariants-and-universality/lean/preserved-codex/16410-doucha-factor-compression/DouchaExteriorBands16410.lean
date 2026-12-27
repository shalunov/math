import DouchaBlockCuts16410
import DouchaAlternatingRoster16410

/-! The colour and true exterior endpoints of each canonical interval,
constructed from the original two model graphs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option maxRecDepth 8500

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

theorem outside_at_read {B n w A i : M.obj} (W : M.Map w n A) (hi : M.mem i n) :
    OutsideAt M w B i ↔ ¬M.mem (M.app w i) B := by
  constructor
  · rintro ⟨x,xr,no⟩ h
    exact no ((map_at W xr) ▸ h)
  · intro h
    exact ⟨_,(W.2 _ hi).2,h⟩

private theorem below_cut {b n x : M.obj} (hn : M.mem n M.omega)
    (hb : M.mem b (M.succ n)) (hx : M.mem x b) : M.mem x n := by
  rcases (M.mem_succ _ _).mp hb with h|h
  · exact M.omega_ord.2.1 _ hn _ h _ hx
  · exact h ▸ hx

private theorem inside_omega {n x : M.obj} (hn : M.mem n M.omega)
    (hx : M.mem x (M.succ n)) : M.mem x M.omega :=
  M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ hx

/-- Actual last exterior predecessor, derived by restricting the exact
word graph and using the checked model-finite last-mark result. -/
theorem latest_exterior_before {A B n w b : M.obj}
    (hn : M.mem n M.omega) (W : M.Map w n A) (hb : M.mem b (M.succ n))
    (existsOut : ∃ j, M.mem j b ∧ OutsideAt M w B j) :
    ∃ j, LatestExterior M w B j b := by
  obtain ⟨pre,P,read⟩ := restrict_map W (fun _ ht => below_cut hn hb ht)
  have readOut (i) (hi : M.mem i b) :
      OutsideAt M pre B i ↔ OutsideAt M w B i := by
    rw [outside_at_read P hi,outside_at_read W (below_cut hn hb hi),read i hi]
  have notAll : ¬SignedLettersIn M pre b B := by
    rintro h
    obtain ⟨j,hj,jout⟩ := existsOut
    exact (outside_at_read P hj).mp ((readOut j hj).mpr jout) (h _ _ hj (P.2 _ hj).2)
  obtain ⟨j,a,mark⟩ := last_exterior (inside_omega hn hb) P notAll
  refine ⟨j,mark.index,(readOut j mark.index).mp ⟨a,mark.read,mark.exterior⟩,?_⟩
  intro t tb jt tout
  obtain ⟨x,xr,no⟩ := (readOut t tb).mpr tout
  exact no (mark.tail _ _ tb jt xr)

private theorem least_exterior_band {w B a b : M.obj}
    (h : ∃ j, M.mem j b ∧ ¬M.mem j a ∧ OutsideAt M w B j) :
    ∃ j, M.mem j b ∧ ¬M.mem j a ∧ OutsideAt M w B j ∧
      ∀ t, M.mem t b → ¬M.mem t a → OutsideAt M w B t → ¬M.mem t j := by
  obtain ⟨V,R⟩ := M.cut b (push a (push w (M.env B)))
    (fun s => ¬M.mem (s 0) (s 1) ∧ OutsideAt M (s 2) (s 3) (s 0))
    ((D.atom M 0 1).neg.both (dOutsideAt M 2 3 0))
  change ∀ t, M.mem t V ↔ M.mem t b ∧ ¬M.mem t a ∧ OutsideAt M w B t at R
  obtain ⟨q,qi,qna,qo⟩ := h
  obtain ⟨j,hj,min⟩ := M.laws.foundation V (nonempty_set ((R q).mpr ⟨qi,qna,qo⟩))
  obtain ⟨jB,jNA,jOut⟩ := (R j).mp hj
  exact ⟨j,jB,jNA,jOut,fun t tb tna tout below => min t below ((R t).mpr ⟨tb,tna,tout⟩)⟩

/-- Both marked positions are original exterior positions in the arc,
and the original exterior tags of the arc are constant. -/
structure ExteriorBand (M : ZFCModel.{0}) (w tags B a b first last : M.obj) : Prop where
  firstIn : M.mem first b ∧ ¬M.mem first a ∧ OutsideAt M w B first
  lastIn : M.mem last b ∧ ¬M.mem last a ∧ OutsideAt M w B last
  firstLeast : ∀ t, M.mem t b → ¬M.mem t a → OutsideAt M w B t → ¬M.mem t first
  lastGreatest : ∀ t, M.mem t b → M.mem last t → ¬OutsideAt M w B t
  colour : ∀ t, M.mem t b → ¬M.mem t a → OutsideAt M w B t → M.app tags t = M.app tags first

/-- Each genuine arc between adjacent canonical cuts contains original
exterior input, with actual least and last exterior positions, and no
change in genuine exterior colour inside the arc. -/
theorem adjacent_exterior_band {A B n w tags k T g j : M.obj}
    (hn : M.mem n M.omega) (W : M.Map w n A) (C : M.Map tags n M.two)
    (R : CanonicalBlockCuts M w tags B n k T g) (hj : M.mem j k)
    (hasOut : ∃ i, M.mem i n ∧ OutsideAt M w B i) :
    ∃ p q, ExteriorBand M w tags B (M.app g j) (M.app g (M.succ j)) p q := by
  classical
  let a := M.app g j
  let b := M.app g (M.succ j)
  obtain ⟨aT,bT,ab,noCut⟩ := adjacent_block_cuts R hj
  change M.mem a T at aT
  change M.mem b T at bT
  change M.mem a b at ab
  change ∀ t, M.mem a t → M.mem t b → ¬M.mem t T at noCut
  obtain ⟨aBound,aCut⟩ := (R.exactSet a).mp aT
  obtain ⟨bBound,bCut⟩ := (R.exactSet b).mp bT
  have an := below_cut hn bBound ab
  have aω := M.omega_ord.1 _ hn _ an
  have bω := inside_omega hn bBound
  have hasBand : ∃ i, M.mem i b ∧ ¬M.mem i a ∧ OutsideAt M w B i := by
    rcases aCut with az|nn|⟨outA,_⟩
    · rcases bCut with bz|bn|⟨_,x,_,_,before,_,_,_⟩
      · exact (M.laws.empty_spec _ (bz ▸ ab)).elim
      · obtain ⟨x,hx,xout⟩ := hasOut
        exact ⟨x,bn.symm ▸ hx,fun xa => M.laws.empty_spec _ (az ▸ xa),xout⟩
      · exact ⟨x,before.1,fun xa => M.laws.empty_spec _ (az ▸ xa),before.2.1⟩
    · exact (not_self M n (nn ▸ an)).elim
    · exact ⟨a,ab,not_self M a,outA⟩
  obtain ⟨first,fB,fNA,fOut,fMin⟩ := least_exterior_band hasBand
  have fN := below_cut hn bBound fB
  have fω := M.omega_ord.1 _ hn _ fN
  obtain ⟨last,lastBefore⟩ := latest_exterior_before hn W bBound ⟨first,fB,fOut⟩
  have lastNA : ¬M.mem last a := by
    intro la
    have lω := M.omega_ord.1 _ bω _ lastBefore.1
    rcases M.omega_ord.2.2 _ _ fω lω with e|h|h
    · exact fNA (e.symm ▸ la)
    · exact fNA (M.omega_ord.2.1 _ aω _ la _ h)
    · exact lastBefore.2.2 first fB h fOut
  refine ⟨first,last,⟨⟨fB,fNA,fOut⟩,⟨lastBefore.1,lastNA,lastBefore.2.1⟩,fMin,lastBefore.2.2,?_⟩⟩
  intro x xb xa xout
  apply Classical.byContradiction
  intro wrong
  let col := M.app tags first
  obtain ⟨Bad,BR⟩ := M.cut b (push a (push w (push B (push tags (M.env col)))))
    (fun s => ¬M.mem (s 0) (s 1) ∧ OutsideAt M (s 2) (s 3) (s 0) ∧
      ∃ t, M.atPair (s 4) (s 0) t ∧ t ≠ s 5)
    ((D.atom M 0 1).neg.both ((dOutsideAt M 2 3 0).both
      (D.some ((D.atPair M 5 1 0).both (D.equal M 0 6).neg))))
  change ∀ t, M.mem t Bad ↔ M.mem t b ∧ ¬M.mem t a ∧ OutsideAt M w B t ∧
      ∃ c, M.atPair tags t c ∧ c ≠ col at BR
  have xBad := (BR x).mpr ⟨xb,xa,xout,_,(C.2 _ (below_cut hn bBound xb)).2,wrong⟩
  obtain ⟨d,dBad,min⟩ := M.laws.foundation Bad (nonempty_set xBad)
  obtain ⟨db,da,dout,colour,dc,diff⟩ := (BR d).mp dBad
  have dN := below_cut hn bBound db
  have dω := M.omega_ord.1 _ hn _ dN
  have dShift : M.mem d (M.succ n) := (M.mem_succ _ _).mpr (.inl dN)
  have colourEq : M.app tags d = colour := map_at C dc
  have firstd : M.mem first d := by
    rcases M.omega_ord.2.2 _ _ fω dω with e|h|h
    · exact (diff (colourEq.symm.trans (congrArg (M.app tags) e.symm))).elim
    · exact h
    · exact (fMin d db da dout h).elim
  obtain ⟨v,latest⟩ := latest_exterior_before hn W dShift ⟨first,firstd,fOut⟩
  have vω := M.omega_ord.1 _ dω _ latest.1
  have vb := M.omega_ord.2.1 _ bω _ db _ latest.1
  have vN := below_cut hn bBound vb
  have va : ¬M.mem v a := by
    intro h
    rcases M.omega_ord.2.2 _ _ fω vω with e|l|l
    · exact fNA (e.symm ▸ h)
    · exact fNA (M.omega_ord.2.1 _ aω _ h _ l)
    · exact latest.2.2 first firstd l fOut
  have ve : M.app tags v = col := by
    apply Classical.byContradiction
    intro h
    exact min v latest.1 ((BR v).mpr ⟨vb,va,latest.2.1,_,(C.2 _ vN).2,h⟩)
  have ad : M.mem a d := by
    rcases M.omega_ord.2.2 _ _ aω dω with e|l|l
    · exact (fNA (e.symm ▸ firstd)).elim
    · exact l
    · exact (da l).elim
  have cCut : IsBlockCut M w tags B M.empty n d :=
    .inr (.inr ⟨dout,v,_,colour,latest,(C.2 _ vN).2,dc,fun eq => diff (eq.symm.trans ve)⟩)
  exact noCut d ad db ((R.exactSet d).mpr ⟨dShift,cCut⟩)

/-- For two neighboring canonical bands, the originals' exterior
colours differ at their actual least exterior positions. -/
theorem adjacent_exterior_colours {B n w tags a b c p q u v : M.obj}
    (hn : M.mem n M.omega) (C : M.Map tags n M.two)
    (ab : M.mem a b) (bc : M.mem b c) (cBound : M.mem c (M.succ n))
    (cut : IsBlockCut M w tags B M.empty n b)
    (left : ExteriorBand M w tags B a b p u)
    (right : ExteriorBand M w tags B b c q v) :
    M.app tags p ≠ M.app tags q := by
  have bn := below_cut hn cBound bc
  have bω := M.omega_ord.1 _ hn _ bn
  have aω := M.omega_ord.1 _ bω _ ab
  have cn := inside_omega hn cBound
  rcases cut with z|en|⟨bOut,j,x,y,before,jx,by',neq⟩
  · exact (M.laws.empty_spec _ (z ▸ ab)).elim
  · exact (not_self M n (en ▸ bn)).elim
  · have jn := M.omega_ord.2.1 _ hn _ bn _ before.1
    have jω := M.omega_ord.1 _ hn _ jn
    have pω := M.omega_ord.1 _ bω _ left.firstIn.1
    have qω := M.omega_ord.1 _ cn _ right.firstIn.1
    have qEq : q = b := by
      rcases M.omega_ord.2.2 _ _ qω bω with e|h|h
      · exact e
      · exact (right.firstIn.2.1 h).elim
      · exact (right.firstLeast b bc (not_self M _) bOut h).elim
    have jNA : ¬M.mem j a := by
      intro h
      rcases M.omega_ord.2.2 _ _ pω jω with e|l|l
      · exact left.firstIn.2.1 (e.symm ▸ h)
      · exact left.firstIn.2.1 (M.omega_ord.2.1 _ aω _ h _ l)
      · exact before.2.2 p left.firstIn.1 l left.firstIn.2.2
    have eq := left.colour j before.1 jNA before.2.1
    intro same
    exact neq ((map_at C jx).symm.trans (eq.trans (same.trans
      ((congrArg (M.app tags) qEq).trans (map_at C by')))))

end IU16410.DouchaMixed
