import DouchaCollapseIndex16410

/-! Contract an actual base-valued window to one nonzero-labelled
row. The original and contracted scans agree at every lifted cut,
and exterior positions strictly decrease in internal cardinality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private def AgreeAt (M : ZFCModel.{0}) (f g i : M.obj) : Prop :=
  ∀ x y, M.atPair f i x → M.atPair g i y → x = y

private theorem dAgreeAt (M : ZFCModel.{0}) (f g i : Nat) :
    M.D (fun s => AgreeAt M (s f) (s g) (s i)) := by unfold AgreeAt; sets16410

/-- Distinct actual offsets from the same cut have identical reads on
the model's omega. No external induction on nonstandard naturals. -/
private theorem offset_reads_agree {a f g : M.obj} (F : NatOffset M a f) (G : NatOffset M a g) :
    ∀ i, M.mem i M.omega → M.app f i = M.app g i := by
  have ok : ∀ i, M.mem i M.omega → AgreeAt M f g i := by
    refine M.induct (push f (M.env g)) (fun s => AgreeAt M (s 1) (s 2) (s 0))
      (dAgreeAt M 1 2 0) ?_ ?_
    · intro x y fx gy
      exact (map_at F.map fx).symm.trans (F.start.trans (G.start.symm.trans (map_at G.map gy)))
    · intro i hi step x y fx gy
      have xi : M.app f (M.succ i) = x := map_at F.map fx
      have yi : M.app g (M.succ i) = y := map_at G.map gy
      have e := step _ _ (F.map.2 i hi).2 (G.map.2 i hi).2
      exact xi.symm.trans ((F.step _ hi).trans
        ((congrArg M.succ e).trans ((G.step _ hi).symm.trans yi)))
  exact fun i hi => ok i hi _ _ (F.map.2 _ hi).2 (G.map.2 _ hi).2

/-- Recover the cut multiplier for any supplied actual window/scan
having the same original literal interval, by offset/read uniqueness. -/
theorem collapse_supplied_window_multiplier (U : GroupCode M)
    {n w p a b k off cut s : M.obj} (hn : M.mem n M.omega)
    (ab : M.mem a b) (bn : M.mem b (M.succ n))
    (W : M.Map w n U.carrier) (P : WordScan U w n p)
    (I : WordInterval M U.carrier w a b k off cut) (S : WordScan U cut k s) :
    U.prod (M.app p a) (M.app s k) = M.app p b := by
  have aω := M.omega_ord.1 _ hn _ (collapse_cut_below hn bn ab)
  have bω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ bn
  obtain ⟨j,g,cut',s',J,Q,eq⟩ := word_interval_scan U hn aω bω (.inr ab)
    (((M.mem_succ _ _).mp bn).elim Or.inr Or.inl) W P
  have same := offset_reads_agree I.shift J.shift
  have kEq : k = j := nat_offset_injective J.shift _ _ I.length J.length
    ((same _ I.length).symm.trans (I.bound.trans J.bound.symm))
  subst j
  have values := scan_agree U I.length I.length S Q (fun t ht _ =>
    ((I.forward _ ht).2.2.trans (congrArg (M.app w) (same _ (M.omega_ord.1 _ I.length _ ht)))).trans
      ((J.forward _ ht).2.2).symm) k
      ((M.mem_succ _ _).mpr (.inr rfl)) ((M.mem_succ _ _).mpr (.inr rfl))
  exact (congrArg (U.prod (M.app p a)) values).trans eq

/-- This is the unchanged original scan restricted to lifted cuts,
not a scan asserted to agree only at the final endpoint. -/
private theorem compose_collapsed_scan (U : GroupCode M) {n a b m s old next lift w p : M.obj}
    (K : CollapseIndex M n a b m s old next lift) (P : WordScan U w n p) :
    ∃ q, M.Map q (M.succ m) U.carrier ∧
      ∀ i, M.mem i (M.succ m) → M.app q i = M.app p (M.app lift i) := by
  obtain ⟨r,R⟩ := M.relate (M.succ m) U.carrier (push lift (M.env p))
    (fun x => ∃ t, M.atPair (x 2) (x 0) t ∧ M.atPair (x 3) t (x 1)) (by sets16410)
  change M.Rel (M.succ m) U.carrier r (fun i x => ∃ t, M.atPair lift i t ∧ M.atPair p t x) at R
  obtain ⟨q,Q,read⟩ := select R (fun i hi =>
    have oldI := (K.map.2 i hi).1
    ⟨_,(P.map.2 _ oldI).1,_,(K.map.2 _ hi).2,(P.map.2 _ oldI).2⟩)
  refine ⟨q,Q,fun i hi => ?_⟩
  obtain ⟨t,it,tx⟩ := read i hi
  exact ((congrArg (M.app p) (map_at K.map it)).trans (map_at P.map tx)).symm

private theorem exterior_drop {B A n a b m s old next lift w q x : M.obj}
    (hn : M.mem n M.omega) (K : CollapseIndex M n a b m s old next lift)
    (W : M.Map w n A) (Q : M.Map q m A)
    (xB : M.mem x B) (pivot : M.app q a = x)
    (retained : ∀ t, M.mem t m → t ≠ a →
      M.mem (M.app lift t) n ∧ (M.mem (M.app lift t) a ∨ ¬M.mem (M.app lift t) b) ∧
        M.app q t = M.app w (M.app lift t))
    (omitted : ∃ t, M.mem t n ∧ M.mem t b ∧ ¬M.mem t a ∧ OutsideAt M w B t) :
    ∃ before after, (∀ t, M.mem t before ↔ M.mem t n ∧ OutsideAt M w B t) ∧
      (∀ t, M.mem t after ↔ M.mem t m ∧ OutsideAt M q B t) ∧ StrictCard M after before := by
  obtain ⟨before,BR⟩ := M.cut n (push w (M.env B)) (fun s => OutsideAt M (s 1) (s 2) (s 0))
    (dOutsideAt M 1 2 0)
  obtain ⟨after,AR⟩ := M.cut m (push q (M.env B)) (fun s => OutsideAt M (s 1) (s 2) (s 0))
    (dOutsideAt M 1 2 0)
  change ∀ t, M.mem t before ↔ M.mem t n ∧ OutsideAt M w B t at BR
  change ∀ t, M.mem t after ↔ M.mem t m ∧ OutsideAt M q B t at AR
  obtain ⟨z,zn,zb,za,zout⟩ := omitted
  obtain ⟨ret,RR⟩ := M.cut before (M.env z) (fun s => s 0 ≠ s 1) (by sets16410)
  change ∀ t, M.mem t ret ↔ M.mem t before ∧ t ≠ z at RR
  have total (t) (ht : M.mem t after) : M.mem (M.app lift t) ret := by
    obtain ⟨tm,tout⟩ := (AR t).mp ht
    have ne : t ≠ a := by
      intro e
      subst t
      exact (outside_at_read Q tm).mp tout (pivot.symm ▸ xB)
    obtain ⟨oldN,side,read⟩ := retained t tm ne
    have oldOut := (outside_at_read W oldN).mpr (read ▸ (outside_at_read Q tm).mp tout)
    refine (RR _).mpr ⟨(BR _).mpr ⟨oldN,oldOut⟩,fun e => ?_⟩
    exact side.elim (fun h => za (e ▸ h)) (fun h => h (e.symm ▸ zb))
  obtain ⟨f,FR⟩ := M.relate after ret (M.env lift) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change M.Rel after ret f (M.atPair lift) at FR
  obtain ⟨F,Fr⟩ := FR.map (fun t ht => by
    have ti := (M.mem_succ _ _).mpr (.inl ((AR t).mp ht).1)
    exact ⟨_,total t ht,(K.map.2 _ ti).2,fun _ _ h => (map_at K.map h).symm⟩)
  have inj : M.InjOn f after := by
    intro u v hu hv e
    have uM := ((AR u).mp hu).1
    have vM := ((AR v).mp hv).1
    have uω := M.omega_ord.1 _ K.len _ uM
    have vω := M.omega_ord.1 _ K.len _ vM
    have uu := (M.mem_succ _ _).mpr (.inl uM)
    have vv := (M.mem_succ _ _).mpr (.inl vM)
    have ee := ((map_at K.map (Fr u hu)).trans e).trans (map_at K.map (Fr v hv)).symm
    rcases M.omega_ord.2.2 _ _ uω vω with q|q|q
    · exact q
    · exact (not_self M _ (ee ▸ (K.order _ _ uu vv).mp q)).elim
    · exact (not_self M _ (ee.symm ▸ (K.order _ _ vv uu).mp q)).elim
  have fin := finite_of_le (sub_bound (fun t ht => ((BR t).mp ht).1)) hn
  exact ⟨before,after,BR,AR,strict_card_from_omission fin
    (fun t ht => ((RR t).mp ht).1) ((BR _).mpr ⟨zn,zout⟩)
    (fun h => ((RR _).mp h).2 rfl) ⟨f,F,inj⟩⟩

/-- Output is actual tapes, actual cut map, actual reindexed scan, and
the strict exterior-cardinality comparison on the two exact sets. -/
structure PaddedCollapse (M : ZFCModel.{0}) (U : GroupCode M)
    (B L R n w tags flags p a b v colour m q tag' flag' p' lift before after : M.obj) : Prop where
  index : ∃ s old next, CollapseIndex M n a b m s old next lift
  rows : TaggedFactorWord M L R U.carrier m q tag'
  flagsMap : M.Map flag' m M.two
  zeroBase : ∀ i, M.mem i m → M.app flag' i = M.empty → M.mem (M.app q i) B
  newScan : WordScan U q m p'
  scanReads : ∀ i, M.mem i (M.succ m) → M.app p' i = M.app p (M.app lift i)
  wholeProduct : M.app p' m = M.app p n
  placeholder : M.mem a m ∧ M.app q a = v ∧ M.app tag' a = colour ∧ M.app flag' a = M.one
  retained : ∀ i, M.mem i m → i ≠ a → M.mem (M.app lift i) n ∧
    (M.mem (M.app lift i) a ∨ ¬M.mem (M.app lift i) b) ∧
    M.app q i = M.app w (M.app lift i) ∧ M.app tag' i = M.app tags (M.app lift i) ∧
    M.app flag' i = M.app flags (M.app lift i) ∧ M.app lift (M.succ i) = M.succ (M.app lift i)
  oldExterior : ∀ t, M.mem t before ↔ M.mem t n ∧ OutsideAt M w B t
  newExterior : ∀ t, M.mem t after ↔ M.mem t m ∧ OutsideAt M q B t
  decrease : StrictCard M after before

/-- Contract the supplied real base window to its actual product.
The inserted row receives the chosen factor label and nonzero flag. -/
theorem padded_collapse (U : GroupCode M) {B L R n w tags flags p a b k off cut scan colour : M.obj}
    (hn : M.mem n M.omega) (ab : M.mem a b) (bn : M.mem b (M.succ n))
    (W : TaggedFactorWord M L R U.carrier n w tags) (P : WordScan U w n p)
    (F : M.Map flags n M.two)
    (zeroBase : ∀ i, M.mem i n → M.app flags i = M.empty → M.mem (M.app w i) B)
    (I : WordInterval M U.carrier w a b k off cut) (S : WordScan U cut k scan)
    (base : M.mem (M.app scan k) B)
    (factor : (colour = M.empty ∧ M.mem (M.app scan k) L) ∨
      (colour = M.one ∧ M.mem (M.app scan k) R))
    (omitted : ∃ t, M.mem t n ∧ M.mem t b ∧ ¬M.mem t a ∧ OutsideAt M w B t) :
    ∃ m q tag' flag' p' lift before after,
      PaddedCollapse M U B L R n w tags flags p a b (M.app scan k) colour m q tag' flag' p' lift before after := by
  obtain ⟨m,s,old,next,lift,K⟩ := collapse_index M hn ab bn
  obtain ⟨am,start,finish,here,down⟩ := collapse_index_boundaries hn ab bn K
  let v := M.app scan k
  have vU := (S.map.2 k ((M.mem_succ _ _).mpr (.inr rfl))).1
  have one : M.mem M.one M.two := (M.mem_succ _ _).mpr (.inr rfl)
  have zero : M.mem M.empty M.two := (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
  have colourM : M.mem colour M.two := factor.elim (fun h => h.1.symm ▸ zero) (fun h => h.1.symm ▸ one)
  obtain ⟨q,Q,qA,qBefore,qAfter⟩ := collapse_tape hn ab bn K W.words vU
  obtain ⟨tag',Tag,tA,tBefore,tAfter⟩ := collapse_tape hn ab bn K W.tagsMap colourM
  obtain ⟨flag',Flag,fA,fBefore,fAfter⟩ := collapse_tape hn ab bn K F one
  obtain ⟨p',P',read⟩ := compose_collapsed_scan U K P
  have retained (i) (hi : M.mem i m) (ne : i ≠ a) :
      M.mem (M.app lift i) n ∧ (M.mem (M.app lift i) a ∨ ¬M.mem (M.app lift i) b) ∧
      M.app q i = M.app w (M.app lift i) ∧ M.app tag' i = M.app tags (M.app lift i) ∧
      M.app flag' i = M.app flags (M.app lift i) ∧ M.app lift (M.succ i) = M.succ (M.app lift i) := by
    obtain ⟨nI,side,word,step⟩ := collapse_retained hn ab bn K qBefore qAfter hi ne
    obtain ⟨_,_,tag,_⟩ := collapse_retained hn ab bn K tBefore tAfter hi ne
    obtain ⟨_,_,flag,_⟩ := collapse_retained hn ab bn K fBefore fAfter hi ne
    exact ⟨nI,side,word,tag,flag,step⟩
  have actual : WordScan U q m p' := by
    refine ⟨P',(read _ (collapse_zero_bound K.len)).trans ((congrArg (M.app p) start).trans P.start),?_⟩
    intro i hi
    rw [read _ (((collapse_succ_le K.len hi).elim
      (fun e => (M.mem_succ _ _).mpr (.inr e)) (fun h => (M.mem_succ _ _).mpr (.inl h)))),
      read _ ((M.mem_succ _ _).mpr (.inl hi))]
    by_cases eq : i = a
    · subst i
      rw [down,here,qA]
      exact (collapse_supplied_window_multiplier U hn ab bn W.words P I S).symm
    · obtain ⟨nI,_,word,_,_,step⟩ := retained i hi eq
      rw [step,word,P.step _ nI]
  obtain ⟨before,after,BR,AR,strict⟩ := exterior_drop hn K W.words Q base qA
    (fun t hi ne => by
      obtain ⟨ti,side,e,_,_,_⟩ := retained t hi ne
      exact ⟨ti,side,e⟩) omitted
  have rowType : TaggedFactorWord M L R U.carrier m q tag' := by
    refine ⟨Q,Tag,fun i hi => ?_⟩
    by_cases eq : i = a
    · subst i
      rw [tA,qA]
      exact factor
    · obtain ⟨iN,_,eqW,eqT,_,_⟩ := retained i hi eq
      rw [eqW,eqT]
      exact W.factor _ iN
  have noFalseBase (i) (hi : M.mem i m) (isZero : M.app flag' i = M.empty) :
      M.mem (M.app q i) B := by
    by_cases e : i = a
    · subst i
      exact (M.succ_ne M.empty (fA.symm.trans isZero)).elim
    · obtain ⟨iN,_,eqW,_,eqF,_⟩ := retained i hi e
      rw [eqW]
      exact zeroBase _ iN (eqF.symm.trans isZero)
  exact ⟨m,q,tag',flag',p',lift,before,after,⟨⟨s,old,next,K⟩,rowType,Flag,noFalseBase,actual,read,
    (read m ((M.mem_succ _ _).mpr (.inr rfl))).trans (congrArg (M.app p) finish),
    ⟨am,qA,tA,fA⟩,retained,BR,AR,strict⟩⟩

/-- The matching old subwindow really has the same value as the
compressed subwindow, including windows crossing the new row. -/
theorem collapse_subwindow_product (U : GroupCode M)
    {n a b m s old next lift w p q p' i j : M.obj}
    (hn : M.mem n M.omega) (K : CollapseIndex M n a b m s old next lift)
    (W : M.Map w n U.carrier) (P : WordScan U w n p)
    (Q : M.Map q m U.carrier) (P' : WordScan U q m p')
    (read : ∀ t, M.mem t (M.succ m) → M.app p' t = M.app p (M.app lift t))
    (hi : M.mem i (M.succ m)) (hj : M.mem j (M.succ m)) (ij : i = j ∨ M.mem i j) :
    ∃ c f l r d g h t,
      WordInterval M U.carrier q i j c f l ∧ WordScan U l c r ∧
      WordInterval M U.carrier w (M.app lift i) (M.app lift j) d g h ∧ WordScan U h d t ∧
      M.app r c = M.app t d := by
  have mS := M.laws.infinity.1.2 _ K.len
  have nS := M.laws.infinity.1.2 _ hn
  have jn := (K.map.2 j hj).1
  have in' := (K.map.2 i hi).1
  have liftOrd : M.app lift i = M.app lift j ∨ M.mem (M.app lift i) (M.app lift j) :=
    ij.elim (fun e => .inl (congrArg (M.app lift) e)) (fun e => .inr ((K.order i j hi hj).mp e))
  obtain ⟨c,f,l,r,L,R,short⟩ := word_interval_scan U K.len (M.omega_ord.1 _ mS _ hi)
    (M.omega_ord.1 _ mS _ hj) ij (((M.mem_succ _ _).mp hj).elim Or.inr Or.inl) Q P'
  obtain ⟨d,g,h,t,H,T,long⟩ := word_interval_scan U hn (M.omega_ord.1 _ nS _ in')
    (M.omega_ord.1 _ nS _ jn) liftOrd (((M.mem_succ _ _).mp jn).elim Or.inr Or.inl) W P
  have leftU := (P.map.2 _ in').1
  have rU := (R.map.2 c ((M.mem_succ _ _).mpr (.inr rfl))).1
  have tU := (T.map.2 d ((M.mem_succ _ _).mpr (.inr rfl))).1
  let z := M.app p (M.app lift i)
  have eql : U.prod z (M.app r c) = U.prod z (M.app t d) := by
    rw [read i hi,read j hj] at short
    exact short.trans long.symm
  have cancel (x) (xU : M.mem x U.carrier) : U.prod (U.inverse z) (U.prod z x) = x := by
    have inv : U.prod (U.inverse z) z = U.id := (U.inv_law _ leftU).1
    exact (U.assoc _ _ _ (inverse_mem U leftU) leftU xU).symm.trans
      ((congrArg (fun y => U.prod y x) inv).trans (U.unit_law _ xU).1)
  exact ⟨c,f,l,r,d,g,h,t,L,R,H,T,
    (cancel _ rU).symm.trans ((congrArg (U.prod (U.inverse z)) eql).trans (cancel _ tU))⟩

end IU16410.DouchaMixed
