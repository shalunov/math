import DouchaExteriorBands16410
import DouchaFactorWindow16410

/-! The actual tag and product tables of the canonical contiguous
factor blocks, with the original entire product preserved. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option maxRecDepth 10000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

structure TaggedFactorWord (M : ZFCModel.{0}) (L R U n w tags : M.obj) : Prop where
  words : M.Map w n U
  tagsMap : M.Map tags n M.two
  factor : ∀ i, M.mem i n →
    (M.app tags i = M.empty ∧ M.mem (M.app w i) L) ∨
    (M.app tags i = M.one ∧ M.mem (M.app w i) R)

private def RawBand (M : ZFCModel.{0}) (w tags B a b first last colour : M.obj) : Prop :=
  (M.mem first b ∧ ¬M.mem first a ∧ OutsideAt M w B first) ∧
  (M.mem last b ∧ ¬M.mem last a ∧ OutsideAt M w B last) ∧
  (∀ t, M.mem t b → ¬M.mem t a → OutsideAt M w B t → ¬M.mem t first) ∧
  (∀ t, M.mem t b → M.mem last t → ¬OutsideAt M w B t) ∧
  M.atPair tags first colour ∧
  ∀ t u, M.mem t b → ¬M.mem t a → OutsideAt M w B t → M.atPair tags t u → u = colour

private theorem dRawBand (M : ZFCModel.{0}) (w tags B a b first last colour : Nat) :
    M.D (fun s => RawBand M (s w) (s tags) (s B) (s a) (s b) (s first) (s last) (s colour)) := by
  unfold RawBand
  repeat first | apply dOutsideAt | apply D.atom | apply D.atPair | apply D.equal |
    apply D.both | apply D.every | apply D.neg | apply D.imp

private theorem below_cut {b n x : M.obj} (hn : M.mem n M.omega)
    (hb : M.mem b (M.succ n)) (hx : M.mem x b) : M.mem x n := by
  rcases (M.mem_succ _ _).mp hb with h|h
  · exact M.omega_ord.2.1 _ hn _ h _ hx
  · exact h ▸ hx

private theorem raw_band_iff {w tags B n a b first last colour : M.obj}
    (C : M.Map tags n M.two) (hn : M.mem n M.omega) (hb : M.mem b (M.succ n)) :
    RawBand M w tags B a b first last colour ↔
      ExteriorBand M w tags B a b first last ∧ M.app tags first = colour := by
  constructor
  · rintro ⟨hf,hl,fmin,lmax,clr,all⟩
    have ec := map_at C clr
    exact ⟨⟨hf,hl,fmin,lmax,fun t ht th out =>
      (all t _ ht th out (C.2 _ (below_cut hn hb ht)).2).trans ec.symm⟩,ec⟩
  · rintro ⟨H,rfl⟩
    exact ⟨H.firstIn,H.lastIn,H.firstLeast,H.lastGreatest,
      (C.2 _ (below_cut hn hb H.firstIn.1)).2,
      fun t u ht th out tu => (map_at C tu).symm.trans (H.colour t ht th out)⟩

private def BlockState (M : ZFCModel.{0}) (cuts scan j a b x y : M.obj) : Prop :=
  ∃ s, s = M.succ j ∧ M.atPair cuts j a ∧ M.atPair cuts s b ∧
    M.atPair scan a x ∧ M.atPair scan b y

private theorem dBlockState (M : ZFCModel.{0}) (cuts scan j a b x y : Nat) :
    M.D (fun s => BlockState M (s cuts) (s scan) (s j) (s a) (s b) (s x) (s y)) := by
  unfold BlockState
  sets16410

private def PackedBlock (M : ZFCModel.{0}) (B L R mul w tags cuts scan z o j out : M.obj) : Prop :=
  ∃ a b x y p q t v, out = M.ordered t v ∧ BlockState M cuts scan j a b x y ∧
    RawBand M w tags B a b p q t ∧
    ((t = z ∧ M.mem v L) ∨ (t = o ∧ M.mem v R)) ∧ DouchaRoster.MulValues M mul x v y

private theorem dPackedBlock (M : ZFCModel.{0}) (B L R mul w tags cuts scan z o j out : Nat) :
    M.D (fun s => PackedBlock M (s B) (s L) (s R) (s mul) (s w) (s tags)
      (s cuts) (s scan) (s z) (s o) (s j) (s out)) := by
  unfold PackedBlock
  repeat first | apply dBlockState | apply dRawBand | apply DouchaRoster.dMulValues |
    apply D.some | apply D.orderedEq | apply D.equal | apply D.atom | apply D.both | apply D.either

private theorem select_pair_columns {J A B V r : M.obj} (P : M.Product A B V) (R : M.Map r J V) :
    ∃ x y, M.Map x J A ∧ M.Map y J B ∧
      ∀ i, M.mem i J → M.app r i = M.ordered (M.app x i) (M.app y i) := by
  obtain ⟨u,U⟩ := M.relate J A (M.env r)
    (fun s => ∃ b p, p = M.ordered (s 1) b ∧ M.atPair (s 2) (s 0) p) (by sets16410)
  obtain ⟨v,Vr⟩ := M.relate J B (M.env r)
    (fun s => ∃ a p, p = M.ordered a (s 1) ∧ M.atPair (s 2) (s 0) p) (by sets16410)
  change M.Rel J A u (fun i a => ∃ b p, p = M.ordered a b ∧ M.atPair r i p) at U
  change M.Rel J B v (fun i b => ∃ a p, p = M.ordered a b ∧ M.atPair r i p) at Vr
  obtain ⟨x,X,rx⟩ := select U (fun i hi => by
    obtain ⟨a,b,ha,_,e⟩ := (P _).mp (R.2 i hi).1
    exact ⟨a,ha,b,_,e,(R.2 i hi).2⟩)
  obtain ⟨y,Y,ry⟩ := select Vr (fun i hi => by
    obtain ⟨a,b,_,hb,e⟩ := (P _).mp (R.2 i hi).1
    exact ⟨b,hb,a,_,e,(R.2 i hi).2⟩)
  refine ⟨x,y,X,Y,fun i hi => ?_⟩
  obtain ⟨b,p,e,h⟩ := rx i hi
  obtain ⟨a,q,d,k⟩ := ry i hi
  have eq := ((map_at R h).trans e).symm.trans ((map_at R k).trans d)
  exact ((map_at R h).trans e).trans (congrArg (M.ordered (M.app x i)) (ordered_inj eq).2)

private theorem compose_scan_reads (U : GroupCode M) {n w scan k T g tags B : M.obj}
    (P : WordScan U w n scan) (K : CanonicalBlockCuts M w tags B n k T g) :
    ∃ t, M.Map t (M.succ k) U.carrier ∧
      ∀ j, M.mem j (M.succ k) → M.app t j = M.app scan (M.app g j) := by
  obtain ⟨r,R⟩ := M.relate (M.succ k) U.carrier (push g (M.env scan))
    (fun s => ∃ q, M.atPair (s 2) (s 0) q ∧ M.atPair (s 3) q (s 1)) (by sets16410)
  change M.Rel (M.succ k) U.carrier r (fun j u => ∃ q, M.atPair g j q ∧ M.atPair scan q u) at R
  obtain ⟨t,Tt,rd⟩ := select R (fun j hj =>
    have hit := ((K.exactSet _).mp (K.map.2 j hj).1).1
    ⟨_,(P.map.2 _ hit).1,_,(K.map.2 j hj).2,(P.map.2 _ hit).2⟩)
  refine ⟨t,Tt,fun j hj => ?_⟩
  obtain ⟨q,gq,pp⟩ := rd j hj
  exact (congrArg (M.app scan) (map_at K.map gq)).trans (map_at P.map pp) |>.symm

private theorem mem_succ_at {i k : M.obj} (hk : M.mem k M.omega) (hi : M.mem i k) :
    M.mem (M.succ i) (M.succ k) := by
  have iω := M.omega_ord.1 _ hk _ hi
  rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ iω) hk with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · rcases (M.mem_succ _ _).mp h with r|e
    · exact (not_self M k (M.omega_ord.2.1 _ hk _ hi _ r)).elim
    · exact (not_self M _ (e ▸ hi)).elim

private theorem zero_in_succ {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

/-- The actual local block row. Leading, trailing, and interspersed
base terms remain literal original entries and are absorbed by the
factor inclusion. -/
private theorem actual_packed_block {A C D E n w tags scan k T g i : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ac : M.sub A C) (ad : M.sub A D) (ce : M.sub C E) (de : M.sub D E)
    (hn : M.mem n M.omega)
    (I : TaggedFactorWord M Left.group.carrier Right.group.carrier U.group.carrier n w tags)
    (P : WordScan U.group w n scan) (K : CanonicalBlockCuts M w tags Base.group.carrier n k T g)
    (hasOut : ∃ t, M.mem t n ∧ OutsideAt M w Base.group.carrier t)
    (hi : M.mem i k) :
    ∃ t v, M.mem t M.two ∧ M.mem v U.group.carrier ∧
      PackedBlock M Base.group.carrier Left.group.carrier Right.group.carrier U.group.mul
        w tags g scan M.empty M.one i (M.ordered t v) := by
  let a := M.app g i
  let b := M.app g (M.succ i)
  obtain ⟨aT,bT,ab,_⟩ := adjacent_block_cuts K hi
  have an := ((K.exactSet _).mp aT).1
  have bn := ((K.exactSet _).mp bT).1
  have hA := M.omega_ord.1 _ (M.laws.infinity.1.2 n hn) _ an
  have hB := M.omega_ord.1 _ (M.laws.infinity.1.2 n hn) _ bn
  obtain ⟨p,q,Band⟩ := adjacent_exterior_band hn I.words I.tagsMap K hi hasOut
  have pn := below_cut hn bn Band.firstIn.1
  have tb := (I.tagsMap.2 _ pn).1
  let col := M.app tags p
  have raw := (raw_band_iff I.tagsMap hn bn).mpr ⟨Band,rfl⟩
  obtain ⟨f,FE,FL⟩ := signed_chart_inclusion Base U (fun x hx => ce x (ac x hx))
  have absorbed (Factor : GroupCode M) (colourCheck : ∀ j, M.mem j n → OutsideAt M w Base.group.carrier j →
      M.app tags j = col → M.mem (M.app w j) Factor.carrier) :
      ∀ j, M.mem j b → ¬M.mem j a → M.mem (M.app w j) Factor.carrier ∨
        (∃ x, M.mem x Base.group.carrier ∧ M.atPair f x (M.app w j)) := by
    intro j jb ja
    have jn := below_cut hn bn jb
    by_cases base : M.mem (M.app w j) Base.group.carrier
    · have hit := (FE.1.1.2 _ base).2
      rw [FL _ base] at hit
      exact .inr ⟨_,base,hit⟩
    · have out := (outside_at_read I.words jn).mpr base
      exact .inl (colourCheck j jn out (Band.colour j jb ja out))
  have finish (t v : M.obj) (e : t = col)
      (vf : (t = M.empty ∧ M.mem v Left.group.carrier) ∨ (t = M.one ∧ M.mem v Right.group.carrier))
      (vU : M.mem v U.group.carrier) (prod : U.group.prod (M.app scan a) v = M.app scan b) :
      ∃ t v, M.mem t M.two ∧ M.mem v U.group.carrier ∧
        PackedBlock M Base.group.carrier Left.group.carrier Right.group.carrier U.group.mul
          w tags g scan M.empty M.one i (M.ordered t v) := by
    have iK := (M.mem_succ _ _).mpr (.inl hi)
    have siK := mem_succ_at K.length hi
    have state : BlockState M g scan i a b (M.app scan a) (M.app scan b) :=
      ⟨_,rfl,(K.map.2 _ iK).2,(K.map.2 _ siK).2,(P.map.2 _ an).2,(P.map.2 _ bn).2⟩
    exact ⟨t,v,e.symm ▸ tb,vU,a,b,_,_,p,q,t,v,rfl,state,e.symm ▸ raw,vf,
      (DouchaRoster.mul_values_iff U.group (P.map.2 _ an).1 vU).mpr prod⟩
  rcases I.factor p pn with ⟨zero,_⟩|⟨one,_⟩
  · have known (j) (jn : M.mem j n) (_ : OutsideAt M w Base.group.carrier j)
        (e : M.app tags j = col) : M.mem (M.app w j) Left.group.carrier := by
      rcases I.factor j jn with ⟨_,h⟩|⟨v,_⟩
      · exact h
      · exact (M.succ_ne M.empty (v.symm.trans (e.trans zero))).elim
    obtain ⟨m,_,_,_,_,P',_,contained,prod⟩ := signed_factor_window_product Base Left U ac ce FE FL
      hn hA hB (.inr ab) (((M.mem_succ _ _).mp bn).elim Or.inr Or.inl) I.words P (absorbed Left.group known)
    exact finish col _ rfl (.inl ⟨zero,contained⟩)
      (P'.map.2 m ((M.mem_succ _ _).mpr (.inr rfl))).1 prod
  · have known (j) (jn : M.mem j n) (_ : OutsideAt M w Base.group.carrier j)
        (e : M.app tags j = col) : M.mem (M.app w j) Right.group.carrier := by
      rcases I.factor j jn with ⟨v,_⟩|⟨_,h⟩
      · exact (M.succ_ne M.empty ((e.trans one).symm.trans v)).elim
      · exact h
    obtain ⟨m,_,_,q',I',P',_,contained,prod⟩ := signed_factor_window_product Base Right U ad de FE FL
      hn hA hB (.inr ab) (((M.mem_succ _ _).mp bn).elim Or.inr Or.inl) I.words P (absorbed Right.group known)
    exact finish col _ rfl (.inr ⟨one,contained⟩)
      (P'.map.2 m ((M.mem_succ _ _).mpr (.inr rfl))).1 prod

/-- The coded compressed word and its coded tags, with partwise
original exterior endpoints, factor membership, and exact scan. -/
structure FactorCompression (M : ZFCModel.{0}) (U : GroupCode M)
    (B L R n w tags scan k T cuts small colours result : M.obj) : Prop where
  cutRoster : CanonicalBlockCuts M w tags B n k T cuts
  lengthNonzero : k ≠ M.empty
  wordMap : M.Map small k U.carrier
  tagMap : M.Map colours k M.two
  compressedScan : WordScan U small k result
  preserves : M.app result k = M.app scan n
  tagsAlternate : ∀ j, M.mem (M.succ j) k → M.app colours j ≠ M.app colours (M.succ j)
  factorRows : ∀ j, M.mem j k →
    (M.app colours j = M.empty ∧ M.mem (M.app small j) L) ∨
    (M.app colours j = M.one ∧ M.mem (M.app small j) R)
  endpoints : ∀ j, M.mem j k → ∃ p q,
    ExteriorBand M w tags B (M.app cuts j) (M.app cuts (M.succ j)) p q ∧
      M.app tags p = M.app colours j ∧
      U.prod (M.app scan (M.app cuts j)) (M.app small j) = M.app scan (M.app cuts (M.succ j))

/-- Compress the original tagged list into actual contiguous blocks.
The output maps and their product scan are constructed inside M; no
partition, monochromatic band, or alternation is assumed. -/
theorem canonical_factor_compression {A C D E n w tags scan : M.obj}
    (Base : SignedGroupChart M A) (Left : SignedGroupChart M C) (Right : SignedGroupChart M D)
    (U : SignedGroupChart M E) (ac : M.sub A C) (ad : M.sub A D) (ce : M.sub C E) (de : M.sub D E)
    (hn : M.mem n M.omega)
    (I : TaggedFactorWord M Left.group.carrier Right.group.carrier U.group.carrier n w tags)
    (P : WordScan U.group w n scan)
    (hasOut : ∃ t, M.mem t n ∧ OutsideAt M w Base.group.carrier t) :
    ∃ k T cuts small colours result, FactorCompression M U.group Base.group.carrier
      Left.group.carrier Right.group.carrier n w tags scan k T cuts small colours result := by
  obtain ⟨k,T,g,K⟩ := canonical_cut_roster (w := w) (tags := tags) (B := Base.group.carrier) hn
  obtain ⟨Q,Qr⟩ := M.cartesian M.two U.group.carrier
  let env := push Base.group.carrier (push Left.group.carrier (push Right.group.carrier (push U.group.mul
    (push w (push tags (push g (push scan (push M.empty (M.env M.one)))))))))
  obtain ⟨a,AF⟩ := M.relate k Q env
    (fun s => PackedBlock M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 0) (s 1))
    (dPackedBlock M 5 6 7 8 9 10 11 12 13 14 0 1)
  change M.Rel k Q a (PackedBlock M Base.group.carrier Left.group.carrier Right.group.carrier U.group.mul
    w tags g scan M.empty M.one) at AF
  obtain ⟨pack,PM,PR⟩ := select AF (fun i hi => by
    obtain ⟨t,v,ht,hv,proof⟩ := actual_packed_block Base Left Right U ac ad ce de hn I P K hasOut hi
    exact ⟨M.ordered t v,(Qr _).mpr ⟨t,v,ht,hv,rfl⟩,proof⟩)
  obtain ⟨col,small,C,V,reads⟩ := select_pair_columns Qr PM
  have exactRows (i) (hi : M.mem i k) : ∃ p q,
      ExteriorBand M w tags Base.group.carrier (M.app g i) (M.app g (M.succ i)) p q ∧
      M.app tags p = M.app col i ∧
      ((M.app col i = M.empty ∧ M.mem (M.app small i) Left.group.carrier) ∨
        (M.app col i = M.one ∧ M.mem (M.app small i) Right.group.carrier)) ∧
      U.group.prod (M.app scan (M.app g i)) (M.app small i) = M.app scan (M.app g (M.succ i)) := by
    obtain ⟨a,b,x,y,p,q,t,v,entry,⟨_,rfl,ga,gb,sx,sy⟩,band,grouped,prod⟩ := PR i hi
    have ap := map_at K.map ga
    have bp := map_at K.map gb
    have xp := map_at P.map sx
    have yp := map_at P.map sy
    obtain ⟨ep,eq⟩ := ordered_inj ((reads i hi).symm.trans entry)
    subst a b x y t v
    have bBound := ((K.exactSet _).mp (K.map.2 _ (mem_succ_at K.length hi)).1).1
    obtain ⟨B,tag⟩ := (raw_band_iff I.tagsMap hn bBound).mp band
    refine ⟨p,q,B,tag,grouped,?_⟩
    exact (DouchaRoster.mul_values_iff U.group (pair_domain P.map sx).2 (V.2 _ hi).1).mp prod
  obtain ⟨res,Res,rd⟩ := compose_scan_reads U.group P K
  have preScan : WordScan U.group small k res := by
    refine ⟨Res,(rd _ (zero_in_succ K.length)).trans
      ((congrArg (M.app scan) K.start).trans P.start),?_⟩
    intro j hj
    obtain ⟨_,_,_,_,_,prod⟩ := exactRows j hj
    rw [rd _ (mem_succ_at K.length hj),rd _ ((M.mem_succ _ _).mpr (.inl hj)),prod]
  have kNe : k ≠ M.empty := by
    intro zero
    obtain ⟨i,hi,_⟩ := hasOut
    have nZero := K.finish.symm.trans ((congrArg (M.app g) zero).trans K.start)
    exact M.laws.empty_spec _ (nZero ▸ hi)
  have prev_i (j) (jS : M.mem (M.succ j) k) : M.mem j k :=
    M.omega_ord.2.1 _ K.length _ jS _ ((M.mem_succ _ _).mpr (.inr rfl))
  refine ⟨k,T,g,small,col,res,K,kNe,V,C,preScan,
    (rd _ ((M.mem_succ _ _).mpr (.inr rfl))).trans (congrArg (M.app scan) K.finish),?_,?_,?_⟩
  · intro j hj
    have jI := prev_i j hj
    obtain ⟨p,q,B,tag,_,_⟩ := exactRows j jI
    obtain ⟨l,u,B',tag',_,_⟩ := exactRows (M.succ j) hj
    obtain ⟨_,bt,ab,_⟩ := adjacent_block_cuts K jI
    obtain ⟨_,ct,bc,_⟩ := adjacent_block_cuts K hj
    have diff := adjacent_exterior_colours hn I.tagsMap ab bc
      ((K.exactSet _).mp ct).1 ((K.exactSet _).mp bt).2 B B'
    exact fun eq => diff (tag.trans (eq.trans tag'.symm))
  · intro j hj
    obtain ⟨_,_,_,_,grouped,_⟩ := exactRows j hj
    exact grouped
  · intro j hj
    obtain ⟨p,q,B,tag,_,prod⟩ := exactRows j hj
    exact ⟨p,q,B,tag,prod⟩

end IU16410.DouchaMixed
