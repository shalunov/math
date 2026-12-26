import SINContraction16410

/-! Strictly round the witnessed internal rational cost toward its
positive radius by its actual mediant. The numerator may be zero.
All pair cuts can use one shared smaller positive radius. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

theorem tagged_swap_card {A B P Q : M.obj} (p : Tagged M A B P) (q : Tagged M B A Q) :
    M.Equinum P Q := by
  let test x y :=
    (∃ a, x = M.ordered M.empty a ∧ y = M.ordered M.one a) ∨
    ∃ b, x = M.ordered M.one b ∧ y = M.ordered M.empty b
  have side (A B P Q : M.obj) (p : Tagged M A B P) (q : Tagged M B A Q) : M.AtMost P Q := by
    obtain ⟨r,hr⟩ := M.relate P Q (push M.empty (M.env M.one))
      (fun s => (∃ a, s 0 = M.ordered (s 2) a ∧ s 1 = M.ordered (s 3) a) ∨
        ∃ b, s 0 = M.ordered (s 3) b ∧ s 1 = M.ordered (s 2) b) (by sets16410)
    change M.Rel P Q r test at hr
    refine disjoint_codes hr (fun x hx => ?_) ?_
    · rcases (p x).mp hx with ⟨a,ha,rfl⟩|⟨b,hb,rfl⟩
      · exact ⟨_,(q _).mpr (.inr ⟨a,ha,rfl⟩),.inl ⟨a,rfl,rfl⟩⟩
      · exact ⟨_,(q _).mpr (.inl ⟨b,hb,rfl⟩),.inr ⟨b,rfl,rfl⟩⟩
    · intro x y z _ _ _ px py
      rcases px with ⟨a,rfl,e⟩|⟨a,rfl,e⟩ <;> rcases py with ⟨b,rfl,f⟩|⟨b,rfl,f⟩
      · rw [(ordered_inj (e.symm.trans f)).2]
      · exact (M.succ_ne _ (ordered_inj (e.symm.trans f)).1).elim
      · exact (M.succ_ne _ (ordered_inj (e.symm.trans f)).1.symm).elim
      · rw [(ordered_inj (e.symm.trans f)).2]
  exact antisymm (side A B P Q p q) (side B A Q P q p)

private theorem tagged_strict_right {A B P C D Q : M.obj} (p : Tagged M A B P) (q : Tagged M C D Q)
    (b : FiniteSet M B) (c : FiniteSet M C) (d : FiniteSet M D)
    (a : M.AtMost A C) (lt : StrictCard M B D) : StrictCard M P Q := by
  obtain ⟨c₀,h₀,e₀⟩ := c
  have fA := finite_of_le (ZFCModel.trans a (small_of_equinum e₀)) h₀
  obtain ⟨P',_,hp⟩ := finite_tagged_sum b fA
  obtain ⟨Q',_,hq⟩ := finite_tagged_sum d ⟨c₀,h₀,e₀⟩
  exact strict_card_transport (tagged_strict_left hp hq d ⟨c₀,h₀,e₀⟩ lt a)
    (tagged_swap_card hp p) (tagged_swap_card hq q)

theorem left_tagged_product_distribution {A B C T CA CB P Q : M.obj}
    (t : Tagged M A B T) (ca : M.Product C A CA) (cb : M.Product C B CB)
    (p : M.Product C T P) (q : Tagged M CA CB Q) : M.Equinum P Q := by
  let test x y := ∃ t a b u v, u = M.ordered t a ∧ v = M.ordered b a ∧
    x = M.ordered b u ∧ y = M.ordered t v
  obtain ⟨r,hr⟩ := M.relate P Q (M.env A)
    (fun s => ∃ t a b u v, u = M.ordered t a ∧ v = M.ordered b a ∧
      s 0 = M.ordered b u ∧ s 1 = M.ordered t v) (by sets16410)
  obtain ⟨s,hs⟩ := M.relate Q P (M.env A)
    (fun s => ∃ t a b u v, u = M.ordered t a ∧ v = M.ordered b a ∧
      s 1 = M.ordered b u ∧ s 0 = M.ordered t v) (by sets16410)
  change M.Rel P Q r test at hr
  change M.Rel Q P s (fun y x => test x y) at hs
  refine antisymm (disjoint_codes hr (fun x hx => ?_) ?_) (disjoint_codes hs (fun y hy => ?_) ?_)
  · obtain ⟨c,u,hc,hU,rfl⟩ := (p x).mp hx
    rcases (t _).mp hU with ⟨a,ha,rfl⟩|⟨b,hb,rfl⟩
    · exact ⟨_,(q _).mpr (.inl ⟨_,(ca _).mpr ⟨c,a,hc,ha,rfl⟩,rfl⟩),_,a,c,_,_,rfl,rfl,rfl,rfl⟩
    · exact ⟨_,(q _).mpr (.inr ⟨_,(cb _).mpr ⟨c,b,hc,hb,rfl⟩,rfl⟩),_,b,c,_,_,rfl,rfl,rfl,rfl⟩
  · rintro _ _ y _ _ _ ⟨t,a,b,_,_,rfl,rfl,rfl,e⟩ ⟨t',a',b',_,_,rfl,rfl,rfl,f⟩
    obtain ⟨rfl,v⟩ := ordered_inj (e.symm.trans f)
    obtain ⟨rfl,rfl⟩ := ordered_inj v
    rfl
  · rcases (q y).mp hy with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · obtain ⟨c,a,hc,ha,rfl⟩ := (ca _).mp hv
      exact ⟨_,(p _).mpr ⟨c,_,hc,(t _).mpr (.inl ⟨a,ha,rfl⟩),rfl⟩,_,a,c,_,_,rfl,rfl,rfl,rfl⟩
    · obtain ⟨c,b,hc,hb,rfl⟩ := (cb _).mp hv
      exact ⟨_,(p _).mpr ⟨c,_,hc,(t _).mpr (.inr ⟨b,hb,rfl⟩),rfl⟩,_,b,c,_,_,rfl,rfl,rfl,rfl⟩
  · rintro _ _ x _ _ _ ⟨t,a,b,_,_,rfl,rfl,e,rfl⟩ ⟨t',a',b',_,_,rfl,rfl,f,rfl⟩
    obtain ⟨rfl,u⟩ := ordered_inj (e.symm.trans f)
    obtain ⟨rfl,rfl⟩ := ordered_inj u
    rfl

private theorem positive_inh {n : M.obj} (h : n ≠ M.empty) : ∃ a, M.mem a n := by
  apply Classical.byContradiction
  intro no
  exact h (M.laws.ext _ _ fun x => ⟨fun hx => (no ⟨x,hx⟩).elim,
    fun hx => (M.laws.empty_spec _ hx).elim⟩)

theorem cost_round {a b : M.obj} (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (q : Radius M) (h : CostLT M a b q.num q.den) :
    ∃ r : Radius M, CostLT M a b r.num r.den ∧ r.le q ∧ ¬q.le r := by
  obtain ⟨P,Q,hP,hQ,lt,no⟩ := h
  let fa : FiniteSet M a := ⟨a,ha,antisymm (M.refl_bound _) (M.refl_bound _)⟩
  let fb : FiniteSet M b := ⟨b,hb,antisymm (M.refl_bound _) (M.refl_bound _)⟩
  let fc : FiniteSet M q.num := ⟨q.num,q.numNat,antisymm (M.refl_bound _) (M.refl_bound _)⟩
  let fd : FiniteSet M q.den := ⟨q.den,q.denNat,antisymm (M.refl_bound _) (M.refl_bound _)⟩
  obtain ⟨N,⟨n,hn,en⟩,hN⟩ := finite_tagged_sum fa fc
  obtain ⟨D,⟨d,hd,ed⟩,hD⟩ := finite_tagged_sum fb fd
  obtain ⟨x,hx⟩ := positive_inh q.numPos
  obtain ⟨y,hy⟩ := positive_inh q.denPos
  obtain ⟨f,fm,fi,fo⟩ := en
  obtain ⟨g,gm,gi,go⟩ := ed
  let r : Radius M := ⟨n,d,hn,hd,nonempty_set (fm.2 _ ((hN _).mpr (.inr ⟨x,hx,rfl⟩))).1,
    nonempty_set (gm.2 _ ((hD _).mpr (.inr ⟨y,hy,rfl⟩))).1⟩
  have repN : M.Equinum N n := ⟨f,fm,fi,fo⟩
  have repD : M.Equinum D d := ⟨g,gm,gi,go⟩
  have fP := finite_radius_product ha q.denNat hP
  have fQ := finite_radius_product q.numNat hb hQ
  obtain ⟨A,hA⟩ := M.cartesian a b
  obtain ⟨C,hC⟩ := M.cartesian q.num q.den
  have fA := finite_radius_product ha hb hA
  have fC := finite_radius_product q.numNat q.denNat hC
  obtain ⟨AP,_,hAP⟩ := finite_tagged_sum fA fP
  obtain ⟨AQ,_,hAQ⟩ := finite_tagged_sum fA fQ
  obtain ⟨PC,_,hPC⟩ := finite_tagged_sum fP fC
  obtain ⟨QC,_,hQC⟩ := finite_tagged_sum fQ fC
  have lt₁ := tagged_strict_right hAP hAQ fP fA fQ (M.refl_bound A) ⟨lt,no⟩
  have lt₂ := tagged_strict_left hPC hQC fQ fC ⟨lt,no⟩ (M.refl_bound C)
  obtain ⟨X,hX⟩ := M.cartesian a D
  obtain ⟨Y,hY⟩ := M.cartesian N b
  obtain ⟨Z,hZ⟩ := M.cartesian N q.den
  obtain ⟨W,hW⟩ := M.cartesian q.num D
  obtain ⟨x',hx'⟩ := M.cartesian a d
  obtain ⟨y',hy'⟩ := M.cartesian n b
  obtain ⟨z',hz'⟩ := M.cartesian n q.den
  obtain ⟨w',hw'⟩ := M.cartesian q.num d
  have iso₁ := equinum_transitive (antisymm (sym_bound (left_tagged_product_distribution hD hA hP hX hAP))
      (small_of_equinum (left_tagged_product_distribution hD hA hP hX hAP)))
    (product_equinum hX hx' (antisymm (M.refl_bound _) (M.refl_bound _)) repD)
  have iso₂ := equinum_transitive (antisymm (sym_bound (tagged_product_distribution hN hA hQ hY hAQ))
      (small_of_equinum (tagged_product_distribution hN hA hQ hY hAQ)))
    (product_equinum hY hy' repN (antisymm (M.refl_bound _) (M.refl_bound _)))
  have iso₃ := equinum_transitive (antisymm (sym_bound (tagged_product_distribution hN hP hC hZ hPC))
      (small_of_equinum (tagged_product_distribution hN hP hC hZ hPC)))
    (product_equinum hZ hz' repN (antisymm (M.refl_bound _) (M.refl_bound _)))
  have iso₄ := equinum_transitive (antisymm (sym_bound (left_tagged_product_distribution hD hQ hC hW hQC))
      (small_of_equinum (left_tagged_product_distribution hD hQ hC hW hQC)))
    (product_equinum hW hw' (antisymm (M.refl_bound _) (M.refl_bound _)) repD)
  obtain ⟨h₁,k₁⟩ := strict_card_transport lt₁ iso₁ iso₂
  obtain ⟨h₂,k₂⟩ := strict_card_transport lt₂ iso₃ iso₄
  refine ⟨r,⟨x',y',hx',hy',h₁,k₁⟩,⟨z',w',hz',hw',h₂⟩,?_⟩
  rintro ⟨Z',W',hz,hw,j⟩
  have zez : Z' = w' := M.laws.ext _ _ fun x => (hz x).trans (hw' x).symm
  have wew : W' = z' := M.laws.ext _ _ fun x => (hw x).trans (hz' x).symm
  subst Z' W'
  exact k₂ j

theorem word_cut_rounded (G : GroupCode M) {basis powers x : M.obj} (q : Radius M)
    (s : WordCut M M.empty M.omega G.carrier G.mul G.id basis powers x q.num q.den) :
    ∃ r : Radius M, r.le q ∧ ¬q.le r ∧
      WordCut M M.empty M.omega G.carrier G.mul G.id basis powers x r.num r.den := by
  obtain ⟨a,b,ha,hb,nb,w,lt⟩ := s
  obtain ⟨r,cmp,le,nle⟩ := cost_round ha hb q lt
  exact ⟨r,le,nle,a,b,ha,hb,nb,w,cmp⟩

theorem symmetric_word_cut_rounded (G : GroupCode M) {basis powers x y : M.obj}
    (q : Radius M) (s : SymWordCut G basis powers x y q) :
    ∃ r : Radius M, r.le q ∧ ¬q.le r ∧ SymWordCut G basis powers x y r := by
  obtain ⟨r,rq,qr,R⟩ := word_cut_rounded G q s.1
  obtain ⟨t,tq,qt,T⟩ := word_cut_rounded G q s.2
  rcases radius_le_total r t with le|le
  · exact ⟨t,tq,qt,word_cut_upper G r t le R,T⟩
  · exact ⟨r,rq,qr,R,word_cut_upper G t r le T⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.cost_round
#print axioms IU16410.SINMetric.symmetric_word_cut_rounded
