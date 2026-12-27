import DouchaSignedSquare16410

/-! Contiguous windows of real internal factor lists. The readback
uses the original product scan and the literal signed inclusions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option maxRecDepth 8500

namespace IU16410.DouchaMixed
open ZFCModel SINMetric FreeWord
variable {M : ZFCModel.{0}}

/-- A genuine model-finite shifted restriction to [a,b), with both
enumeration directions and the exact original reads. -/
structure WordInterval (M : ZFCModel.{0}) (A w a b k off cut : M.obj) : Prop where
  length : M.mem k M.omega
  shift : NatOffset M a off
  bound : M.app off k = b
  map : M.Map cut k A
  forward : ∀ j, M.mem j k → M.mem (M.app off j) b ∧ ¬M.mem (M.app off j) a ∧
    M.app cut j = M.app w (M.app off j)
  backward : ∀ t, M.mem t b → ¬M.mem t a → ∃ j, M.mem j k ∧ M.app off j = t ∧
    M.app cut j = M.app w t

private theorem cut_subset {a b : M.obj} (hb : M.mem b M.omega) (h : a = b ∨ M.mem a b) :
    M.sub a b :=
  h.elim (fun e _ p => e ▸ p) (M.omega_ord.2.1 _ hb _)

private theorem cut_in_prefix {a b n : M.obj} (hn : M.mem n M.omega) (hb : b = n ∨ M.mem b n)
    (ha : a = b ∨ M.mem a b) : M.mem a (M.succ n) := by
  rcases hb with rfl|hb
  · exact (M.mem_succ _ _).mpr (ha.elim Or.inr Or.inl)
  · rcases ha with rfl|ha
    · exact (M.mem_succ _ _).mpr (.inl hb)
    · exact (M.mem_succ _ _).mpr (.inl (M.omega_ord.2.1 _ hn _ hb _ ha))

/-- The window belongs to the same coordinate system as the whole
scan. Its product is the actual multiplier between the two cut states. -/
theorem word_interval_scan (U : GroupCode M) {n w p a b : M.obj}
    (hn : M.mem n M.omega) (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (ab : a = b ∨ M.mem a b) (bn : b = n ∨ M.mem b n)
    (W : M.Map w n U.carrier) (P : WordScan U w n p) :
    ∃ k off cut scan, WordInterval M U.carrier w a b k off cut ∧ WordScan U cut k scan ∧
      U.prod (M.app p a) (M.app scan k) = M.app p b := by
  obtain ⟨preword,F,readF⟩ := restrict_map W (cut_subset hn bn)
  obtain ⟨k,off,left,cut,kω,O,endEq,L,C,J⟩ := split_existing_map ha hb ab F
  obtain ⟨pLeft,PL⟩ := word_scan_exists U ha L
  obtain ⟨scan,S⟩ := word_scan_exists U kω C
  have atA := cut_in_prefix hn bn ab
  have atop : M.mem a (M.succ a) := (M.mem_succ _ _).mpr (.inr rfl)
  have leftSame (i) (_ : M.mem i n) (hi : M.mem i a) : M.app w i = M.app left i :=
    (readF i (cut_subset hb ab _ hi)).symm.trans (J.left i hi)
  have PA := scan_agree U hn ha P PL leftSame a atA atop
  have LV : WordValue U left a (M.app p a) := ⟨pLeft,PL,PA.symm ▸ (PL.map.2 _ atop).2⟩
  have RV : WordValue U cut k (M.app scan k) := ⟨scan,S,
    (S.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2⟩
  have all := endEq ▸ joined_word_value U ha kω O J LV RV
  obtain ⟨z,Z,zRead⟩ := all
  have atB := cut_in_prefix hn bn (.inl rfl)
  have btop : M.mem b (M.succ b) := (M.mem_succ _ _).mpr (.inr rfl)
  have zB := scan_agree U hn hb P Z (fun i _ hi => (readF i hi).symm) b atB btop
  have pProduct := (zB.trans (map_at Z.map zRead)).symm
  have rightReads (i) (hi : M.mem i k) : M.app cut i = M.app w (M.app off i) := by
    have lt := (nat_offset_order O (M.omega_ord.1 _ kω _ hi) kω).mp hi
    exact (J.right i hi).symm.trans (readF _ (endEq ▸ lt))
  refine ⟨k,off,cut,scan,⟨kω,O,endEq,C,?_,?_⟩,S,pProduct⟩
  · intro j hj
    have jω := M.omega_ord.1 _ kω _ hj
    exact ⟨endEq ▸ (nat_offset_order O jω kω).mp hj,nat_offset_disjoint O jω,rightReads j hj⟩
  · intro t ht no
    have h := (nat_offset_range O kω t).mp ⟨endEq.symm ▸ ht,no⟩
    obtain ⟨j,hj,pair⟩ := h
    exact ⟨j,hj,map_at O.map pair,(map_at O.map pair) ▸ rightReads j hj⟩

/-- Transfer the closed factor product on all scan states, without
assuming arbitrary ambient factor identification. Both operations are
related by the exact literal inclusion homomorphism. -/
theorem factor_scan_closed {F U : GroupCode M} {f k cut scan : M.obj}
    (emb : Embedding F U f) (literal : ∀ x, M.mem x F.carrier → M.app f x = x)
    (hk : M.mem k M.omega) (S : WordScan U cut k scan)
    (cutF : M.Map cut k F.carrier) :
    ∀ i, M.mem i (M.succ k) → M.mem (M.app scan i) F.carrier := by
  obtain ⟨q,Q⟩ := word_scan_exists F hk cutF
  have inc (x) (h : M.mem x F.carrier) : M.mem x U.carrier :=
    literal x h ▸ (emb.1.1.2 x h).1
  have same (x y) (hx : M.mem x F.carrier) (hy : M.mem y F.carrier) : F.prod x y = U.prod x y := by
    have eq := emb.1.2.2 x y hx hy
    rwa [literal _ (product_mem F hx hy),literal _ hx,literal _ hy] at eq
  have idEq : F.id = U.id := (literal _ F.unit_mem).symm.trans emb.1.2.1
  have S' : WordScan U cut k q := by
    refine ⟨⟨Q.map.1,fun i hi => ⟨inc _ (Q.map.2 i hi).1,(Q.map.2 i hi).2⟩⟩,
      Q.start.trans idEq,fun i hi => ?_⟩
    exact (Q.step i hi).trans (same _ _ (Q.map.2 i ((M.mem_succ _ _).mpr (.inl hi))).1 (cutF.2 i hi).1)
  intro i hi
  exact (scan_agree U hk hk S' S (fun _ _ _ => rfl) i hi hi) ▸ (Q.map.2 i hi).1

/-- A contiguous interval whose terms are in the chosen factor or in
the exact embedded base has a product in that factor. The source gives
the actual multiplier between the original scan's two boundary states. -/
theorem signed_factor_window_product {A C E f n w p a b : M.obj}
    (Base : SignedGroupChart M A) (Factor : SignedGroupChart M C) (U : SignedGroupChart M E)
    (ac : M.sub A C) (ce : M.sub C E)
    (baseEmb : Embedding Base.group U.group f)
    (baseLiteral : ∀ x, M.mem x Base.group.carrier → M.app f x = x)
    (hn : M.mem n M.omega) (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (ab : a = b ∨ M.mem a b) (bn : b = n ∨ M.mem b n)
    (W : M.Map w n U.group.carrier) (P : WordScan U.group w n p)
    (local_terms : ∀ i, M.mem i b → ¬M.mem i a →
      M.mem (M.app w i) Factor.group.carrier ∨
        (∃ x, M.mem x Base.group.carrier ∧ M.atPair f x (M.app w i))) :
    ∃ k off cut scan, WordInterval M U.group.carrier w a b k off cut ∧ WordScan U.group cut k scan ∧
      M.Map cut k Factor.group.carrier ∧ M.mem (M.app scan k) Factor.group.carrier ∧
      U.group.prod (M.app p a) (M.app scan k) = M.app p b := by
  obtain ⟨j,JF,baseInto⟩ := signed_chart_inclusion Base Factor ac
  obtain ⟨g,GU,factorInto⟩ := signed_chart_inclusion Factor U ce
  obtain ⟨k,off,cut,scan,I,S,eq⟩ := word_interval_scan U.group hn ha hb ab bn W P
  have Wf : M.Map cut k Factor.group.carrier := by
    refine ⟨I.map.1,fun t ht => ⟨?_,(I.map.2 t ht).2⟩⟩
    obtain ⟨lo,hi,read⟩ := I.forward t ht
    rw [read]
    rcases local_terms _ lo hi with inF|⟨x,hx,here⟩
    · exact inF
    · have eq := (baseLiteral x hx).symm.trans (map_at baseEmb.1.1 here)
      have hF := (JF.1.1.2 _ hx).1
      rw [baseInto _ hx,eq] at hF
      exact hF
  exact ⟨k,off,cut,scan,I,S,Wf,factor_scan_closed GU factorInto I.length S Wf _
    ((M.mem_succ _ _).mpr (.inr rfl)),eq⟩

end IU16410.DouchaMixed
