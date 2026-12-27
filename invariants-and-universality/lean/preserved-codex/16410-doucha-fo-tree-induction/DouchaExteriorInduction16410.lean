import DouchaRawLocalLaw16410

/-! The complete first-order induction predicate for a balanced tree
on the precise original signed-factor list and scan. No global
producer is assumed by this code. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def RawFactorWord (M : ZFCModel.{0}) (L R A z one two n w tags : M.obj) : Prop :=
  M.Map w n A ∧ M.Map tags n two ∧
    ∀ i, M.mem i n → ∃ x c, M.atPair w i x ∧ M.atPair tags i c ∧
      ((c = z ∧ M.mem x L) ∨ (c = one ∧ M.mem x R))

theorem dRawFactorWord (M : ZFCModel.{0}) (L R A z one two n w tags : Nat) :
    M.D (fun e => RawFactorWord M (e L) (e R) (e A) (e z) (e one) (e two) (e n) (e w) (e tags)) := by
  unfold RawFactorWord
  refine (D.graph M w n A).both ((D.graph M tags n two).both ?_)
  apply D.every
  apply D.imp (D.atom M 0 (n+1))
  iterate 2 apply D.some
  exact (D.atPair M (w+3) 2 1).both ((D.atPair M (tags+3) 2 0).both
    (((D.equal M 0 (z+3)).both (D.atom M 1 (L+3))).either ((D.equal M 0 (one+3)).both (D.atom M 1 (R+3)))))

theorem raw_factor_word_iff {L R A n w tags : M.obj} :
    RawFactorWord M L R A M.empty M.one M.two n w tags ↔ TaggedFactorWord M L R A n w tags := by
  constructor
  · rintro ⟨W,T,H⟩
    refine ⟨W,T,fun i hi => ?_⟩
    obtain ⟨x,c,xr,cr,terms⟩ := H i hi
    rwa [← map_at W xr,← map_at T cr] at terms
  · intro H
    exact ⟨H.words,H.tagsMap,fun i hi => ⟨_,_,(H.words.2 _ hi).2,(H.tagsMap.2 _ hi).2,H.factor i hi⟩⟩

def RawScan (M : ZFCModel.{0}) (A mul id z n top w scan : M.obj) : Prop :=
  top = M.succ n ∧ M.Map scan top A ∧ M.atPair scan z id ∧
    ∀ i j x y b, M.mem i n → j = M.succ i → M.atPair scan i x → M.atPair w i y → M.atPair scan j b →
      DouchaRoster.MulValues M mul x y b

theorem dRawScan (M : ZFCModel.{0}) (A mul id z n top w scan : Nat) :
    M.D (fun e => RawScan M (e A) (e mul) (e id) (e z) (e n) (e top) (e w) (e scan)) := by
  unfold RawScan
  refine (D.succEq M top n).both ((D.graph M scan top A).both ((D.atPair M scan z id).both ?_))
  iterate 5 apply D.every
  exact (D.atom M 4 (n+5)).imp ((D.succEq M 3 4).imp ((D.atPair M (scan+5) 4 2).imp
    ((D.atPair M (w+5) 4 1).imp ((D.atPair M (scan+5) 3 0).imp (DouchaRoster.dMulValues M (mul+5) 2 1 0)))))

theorem raw_scan_iff (U : GroupCode M) {n top w scan : M.obj}
    (hn : M.mem n M.omega) (W : M.Map w n U.carrier) (e : top = M.succ n) :
    RawScan M U.carrier U.mul U.id M.empty n top w scan ↔ WordScan U w n scan := by
  subst top
  constructor
  · rintro ⟨_,P,zero,step⟩
    refine ⟨P,map_at P zero,fun i hi => ?_⟩
    have ih := (M.mem_succ _ _).mpr (.inl hi)
    have sh := (M.mem_succ _ _).mpr ((collapse_succ_le hn hi).elim Or.inr Or.inl)
    exact ((DouchaRoster.mul_values_iff U (P.2 _ ih).1 (W.2 _ hi).1).mp
      (step _ _ _ _ _ hi rfl (P.2 _ ih).2 (W.2 _ hi).2 (P.2 _ sh).2)).symm
  · intro P
    refine ⟨rfl,P.map,P.start ▸ (P.map.2 _ (collapse_zero_bound hn)).2,?_⟩
    rintro i _ x y b hi rfl ix iy ib
    have ex := map_at P.map ix
    have ey := map_at W iy
    have eb := map_at P.map ib
    subst x y b
    exact (DouchaRoster.mul_values_iff U (pair_domain P.map ix).2 (pair_domain W iy).2).mpr (P.step i hi).symm

def ExteriorSet (M : ZFCModel.{0}) (B n w E : M.obj) : Prop :=
  ∀ t, M.mem t E ↔ M.mem t n ∧ OutsideAt M w B t

theorem dExteriorSet (M : ZFCModel.{0}) (B n w E : Nat) :
    M.D (fun s => ExteriorSet M (s B) (s n) (s w) (s E)) := by
  unfold ExteriorSet
  exact D.every ((D.atom M 0 (E+1)).iff ((D.atom M 0 (n+1)).both (dOutsideAt M (w+1) (B+1) 0)))

def RawZeroBase (M : ZFCModel.{0}) (B z n w flags : M.obj) : Prop :=
  ∀ i x, M.mem i n → M.atPair flags i z → M.atPair w i x → M.mem x B

theorem dRawZeroBase (M : ZFCModel.{0}) (B z n w flags : Nat) :
    M.D (fun s => RawZeroBase M (s B) (s z) (s n) (s w) (s flags)) := by
  unfold RawZeroBase
  iterate 2 apply D.every
  exact (D.atom M 1 (n+2)).imp ((D.atPair M (flags+2) 1 (z+2)).imp
    ((D.atPair M (w+2) 1 0).imp (D.atom M 0 (B+2))))

def RawCountedInput (M : ZFCModel.{0})
    (B L R A mul id omega z one two c n top w tags flags scan E : M.obj) : Prop :=
  M.mem n omega ∧ RawFactorWord M L R A z one two n w tags ∧ RawScan M A mul id z n top w scan ∧
    M.Map flags n two ∧ RawZeroBase M B z n w flags ∧ M.atPair scan n id ∧ ExteriorSet M B n w E ∧ M.Equinum E c

theorem dRawCountedInput (M : ZFCModel.{0})
    (B L R A mul id omega z one two c n top w tags flags scan E : Nat) :
    M.D (fun e => RawCountedInput M (e B) (e L) (e R) (e A) (e mul) (e id) (e omega) (e z) (e one)
      (e two) (e c) (e n) (e top) (e w) (e tags) (e flags) (e scan) (e E)) :=
  (D.atom M n omega).both ((dRawFactorWord M L R A z one two n w tags).both
    ((dRawScan M A mul id z n top w scan).both ((D.graph M flags n two).both
    ((dRawZeroBase M B z n w flags).both ((D.atPair M scan n id).both ((dExteriorSet M B n w E).both (D.equi M E c)))))))

structure CountedInput (M : ZFCModel.{0}) (U : GroupCode M)
    (B L R c n w tags flags scan E : M.obj) : Prop where
  length : M.mem n M.omega
  word : TaggedFactorWord M L R U.carrier n w tags
  scanRead : WordScan U w n scan
  flagMap : M.Map flags n M.two
  zeroBase : ∀ i, M.mem i n → M.app flags i = M.empty → M.mem (M.app w i) B
  identity : M.app scan n = U.id
  exterior : ExteriorSet M B n w E
  count : M.Equinum E c

theorem raw_counted_input_iff (U : GroupCode M)
    {B L R c n top w tags flags scan E : M.obj} :
    RawCountedInput M B L R U.carrier U.mul U.id M.omega M.empty M.one M.two c n top w tags flags scan E ↔
      top = M.succ n ∧ CountedInput M U B L R c n w tags flags scan E := by
  constructor
  · rintro ⟨hn,I,S,F,zero,fin,ext,card⟩
    have topE := S.1
    have W := raw_factor_word_iff.mp I
    have P := (raw_scan_iff U hn W.words topE).mp S
    exact ⟨topE,hn,W,P,F,fun i hi eq => zero i _ hi (eq ▸ (F.2 _ hi).2) (W.words.2 _ hi).2,
      map_at P.map fin,ext,card⟩
  · rintro ⟨topE,H⟩
    exact ⟨H.length,raw_factor_word_iff.mpr H.word,
      (raw_scan_iff U H.length H.word.words topE).mpr H.scanRead,H.flagMap,
      fun i _ hi fl wf => (map_at H.word.words wf) ▸ H.zeroBase i hi (map_at H.flagMap fl),
      H.identity ▸ (H.scanRead.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2,H.exterior,H.count⟩

def RawBalancedExists (M : ZFCModel.{0}) (B L R omega z mul n top w flags scan : M.obj) : Prop :=
  ∃ N space parent depth paths lo hi value,
    RawEvalTree M omega z B mul n scan N space parent depth paths lo hi value ∧
    RawLocalLaw M B L R n top w flags z N depth paths lo hi

theorem dRawBalancedExists (M : ZFCModel.{0}) (B L R omega z mul n top w flags scan : Nat) :
    M.D (fun e => RawBalancedExists M (e B) (e L) (e R) (e omega) (e z) (e mul) (e n) (e top) (e w) (e flags) (e scan)) := by
  unfold RawBalancedExists
  iterate 8 apply D.some
  exact (dRawEvalTree M (omega+8) (z+8) (B+8) (mul+8) (n+8) (scan+8) 7 6 5 4 3 2 1 0).both
    (dRawLocalLaw M (B+8) (L+8) (R+8) (n+8) (top+8) (w+8) (flags+8) (z+8) 7 4 3 2 1)

def BalancedTreeExists (M : ZFCModel.{0}) (U : GroupCode M) (B L R n w flags scan : M.obj) : Prop :=
  ∃ N space parent depth paths lo hi value,
    InternalEvalTreeCode M U B n scan N space parent depth paths lo hi value ∧
      EvalLocalLaw M B L R n w flags N depth paths lo hi

theorem raw_balanced_exists_iff (U : GroupCode M) {B L R n w flags scan : M.obj}
    (hn : M.mem n M.omega) (W : M.Map w n U.carrier) (F : M.Map flags n M.two)
    (P : WordScan U w n scan) (embed : M.sub B U.carrier) :
    RawBalancedExists M B L R M.omega M.empty U.mul n (M.succ n) w flags scan ↔
      BalancedTreeExists M U B L R n w flags scan := by
  constructor
  · rintro ⟨N,space,parent,depth,paths,lo,hi,val,T,localLaw⟩
    have H := (raw_eval_tree_iff U P embed).mp T
    exact ⟨N,space,parent,depth,paths,lo,hi,val,H,(raw_local_law_iff U hn W F H).mp localLaw⟩
  · rintro ⟨N,space,parent,depth,paths,lo,hi,val,H,law⟩
    exact ⟨N,space,parent,depth,paths,lo,hi,val,(raw_eval_tree_iff U P embed).mpr H,
      (raw_local_law_iff U hn W F H).mpr law⟩

def RawAtCount (M : ZFCModel.{0}) (B L R A mul id omega z one two c : M.obj) : Prop :=
  ∀ n top w tags flags scan E, RawCountedInput M B L R A mul id omega z one two c n top w tags flags scan E →
    RawBalancedExists M B L R omega z mul n top w flags scan

theorem dRawAtCount (M : ZFCModel.{0}) (B L R A mul id omega z one two c : Nat) :
    M.D (fun e => RawAtCount M (e B) (e L) (e R) (e A) (e mul) (e id) (e omega) (e z) (e one) (e two) (e c)) := by
  unfold RawAtCount
  iterate 7 apply D.every
  exact (dRawCountedInput M (B+7) (L+7) (R+7) (A+7) (mul+7) (id+7) (omega+7) (z+7) (one+7) (two+7)
    (c+7) 6 5 4 3 2 1 0).imp (dRawBalancedExists M (B+7) (L+7) (R+7) (omega+7) (z+7) (mul+7) 6 5 4 2 1)

def ActualAtCount (M : ZFCModel.{0}) (U : GroupCode M) (B L R c : M.obj) : Prop :=
  ∀ n w tags flags scan E, CountedInput M U B L R c n w tags flags scan E →
    BalancedTreeExists M U B L R n w flags scan

theorem raw_at_count_iff (U : GroupCode M) (B L R c : M.obj) (embed : M.sub B U.carrier) :
    RawAtCount M B L R U.carrier U.mul U.id M.omega M.empty M.one M.two c ↔ ActualAtCount M U B L R c := by
  constructor
  · intro H n w tags flags scan E input
    have raw := (raw_counted_input_iff U).mpr ⟨rfl,input⟩
    exact (raw_balanced_exists_iff U input.length input.word.words input.flagMap input.scanRead embed).mp
      (H n (M.succ n) w tags flags scan E raw)
  · intro H n top w tags flags scan E raw
    obtain ⟨rfl,input⟩ := (raw_counted_input_iff U).mp raw
    exact (raw_balanced_exists_iff U input.length input.word.words input.flagMap input.scanRead embed).mpr
      (H n w tags flags scan E input)

/-- Actual model-omega strong induction on a first-order predicate,
rather than external induction on a possibly nonstandard carrier. -/
theorem model_omega_strong (M : ZFCModel.{0}) (env : Nat → M.obj) (P : (Nat → M.obj) → Prop)
    (dP : M.D P)
    (step : ∀ t, M.mem t M.omega → (∀ i, M.mem i t → P (push i env)) → P (push t env)) :
    ∀ t, M.mem t M.omega → P (push t env) := by
  intro t ht
  apply Classical.byContradiction
  intro no
  obtain ⟨bad,H⟩ := M.cut M.omega env (fun s => ¬P s) dP.neg
  obtain ⟨x,hx,min⟩ := M.laws.foundation bad (nonempty_set ((H t).mpr ⟨ht,no⟩))
  obtain ⟨xw,fail⟩ := (H x).mp hx
  apply fail (step x xw ?_)
  intro y yx
  apply Classical.byContradiction
  intro badY
  exact min y yx ((H y).mpr ⟨M.omega_ord.1 _ xw _ yx,badY⟩)

/-- Exact induction gate for the complete first-order tree predicate.
Any later proof still has to provide the actual decreasing step. -/
theorem actual_exterior_count_induction (U : GroupCode M) (B L R : M.obj)
    (embed : M.sub B U.carrier)
    (step : ∀ c, M.mem c M.omega → (∀ d, M.mem d c → ActualAtCount M U B L R d) →
      ActualAtCount M U B L R c) :
    ∀ c, M.mem c M.omega → ActualAtCount M U B L R c := by
  let env := push B (push L (push R (push U.carrier (push U.mul (push U.id
    (push M.omega (push M.empty (push M.one (M.env M.two)))))))))
  have all : ∀ c, M.mem c M.omega →
      RawAtCount M B L R U.carrier U.mul U.id M.omega M.empty M.one M.two c := by
    refine model_omega_strong M env (fun e => RawAtCount M (e 1) (e 2) (e 3) (e 4) (e 5)
      (e 6) (e 7) (e 8) (e 9) (e 10) (e 0)) (dRawAtCount M 1 2 3 4 5 6 7 8 9 10 0) ?_
    intro c hc lower
    apply (raw_at_count_iff U B L R c embed).mpr
    exact step c hc (fun d dc => (raw_at_count_iff U B L R d embed).mp (lower d dc))
  exact fun c hc => (raw_at_count_iff U B L R c embed).mp (all c hc)

/-- Compare exact model-finite cardinal representatives, using the
actual strict comparison proved by the omitted original exterior
slot. This gives a smaller index for the exact induction above. -/
theorem strict_exterior_count_index {E F d c : M.obj}
    (dw : M.mem d M.omega) (cw : M.mem c M.omega)
    (ed : M.Equinum E d) (fc : M.Equinum F c) (lt : StrictCard M E F) : M.mem d c := by
  have h : StrictCard M d c := strict_card_transport lt ed fc
  rcases M.omega_ord.2.2 _ _ dw cw with e|l|r
  · exact (h.2 (e ▸ M.refl_bound d)).elim
  · exact l
  · exact (h.2 (sub_bound (M.omega_ord.2.1 _ dw _ r))).elim

end IU16410.DouchaMixed
