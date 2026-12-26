import SINRoundCost16410

/-! Actual positive slack between strictly ordered radii. The gap is a
finite complement of the original cross-product injection. The summed
radius compares at most the target using only checked Cartesian
reassociation and the literal Radius.sum code. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem eSymm {A B : M.obj} (eq : M.Equinum A B) : M.Equinum B A :=
  antisymm (sym_bound eq) (small_of_equinum eq)

private theorem eRefl (A : M.obj) : M.Equinum A A :=
  antisymm (M.refl_bound A) (M.refl_bound A)

theorem product_associate {A B C AB BC P Q : M.obj}
    (ab : M.Product A B AB) (bc : M.Product B C BC) (p : M.Product AB C P) (q : M.Product A BC Q) :
    M.Equinum P Q := by
  let test x y := ∃ a b c u v, u = M.ordered a b ∧ v = M.ordered b c ∧
    x = M.ordered u c ∧ y = M.ordered a v
  obtain ⟨r,hr⟩ := M.relate P Q (M.env A)
    (fun s => ∃ a b c u v, u = M.ordered a b ∧ v = M.ordered b c ∧
      s 0 = M.ordered u c ∧ s 1 = M.ordered a v) (by sets16410)
  obtain ⟨s,hs⟩ := M.relate Q P (M.env A)
    (fun s => ∃ a b c u v, u = M.ordered a b ∧ v = M.ordered b c ∧
      s 1 = M.ordered u c ∧ s 0 = M.ordered a v) (by sets16410)
  change M.Rel P Q r test at hr
  change M.Rel Q P s (fun y x => test x y) at hs
  refine antisymm (disjoint_codes hr (fun x hx => ?_) ?_) (disjoint_codes hs (fun y hy => ?_) ?_)
  · obtain ⟨u,c,hu,hc,rfl⟩ := (p x).mp hx
    obtain ⟨a,b,ha,hb,rfl⟩ := (ab u).mp hu
    exact ⟨_,(q _).mpr ⟨a,_,ha,(bc _).mpr ⟨b,c,hb,hc,rfl⟩,rfl⟩,a,b,c,_,_,rfl,rfl,rfl,rfl⟩
  · rintro _ _ y _ _ _ ⟨a,b,c,_,_,rfl,rfl,rfl,e⟩ ⟨a',b',c',_,_,rfl,rfl,rfl,f⟩
    obtain ⟨rfl,e⟩ := ordered_inj (e.symm.trans f)
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    rfl
  · obtain ⟨a,u,ha,hu,rfl⟩ := (q y).mp hy
    obtain ⟨b,c,hb,hc,rfl⟩ := (bc u).mp hu
    exact ⟨_,(p _).mpr ⟨_,c,(ab _).mpr ⟨a,b,ha,hb,rfl⟩,hc,rfl⟩,a,b,c,_,_,rfl,rfl,rfl,rfl⟩
  · rintro _ _ x _ _ _ ⟨a,b,c,_,_,rfl,rfl,e,rfl⟩ ⟨a',b',c',_,_,rfl,rfl,f,rfl⟩
    obtain ⟨e,rfl⟩ := ordered_inj (e.symm.trans f)
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    rfl

/-- The strict internal injection splits its target exactly into the
source and a genuine nonempty finite complement. -/
theorem strict_card_complement {P Q : M.obj} (fp : FiniteSet M P) (fq : FiniteSet M Q)
    (lt : StrictCard M P Q) :
    ∃ H N, FiniteSet M H ∧ H ≠ M.empty ∧ Tagged M P H N ∧ M.Equinum N Q := by
  classical
  obtain ⟨f,fm,fi⟩ := lt.1
  obtain ⟨H,hH⟩ := M.cut Q (push P (M.env f))
    (fun s => ¬∃ x, M.mem x (s 1) ∧ M.atPair (s 2) x (s 0)) (by sets16410)
  have hRead (x) : M.mem x H ↔ M.mem x Q ∧ ¬∃ y, M.mem y P ∧ M.atPair f y x := hH x
  have sub : M.sub H Q := fun x hx => ((hRead x).mp hx).1
  have fH := finite_sub sub fq
  have hPos : H ≠ M.empty := by
    intro e
    have onto : M.Onto f P Q := by
      intro z zQ
      apply Classical.byContradiction
      intro fail
      have no : ¬∃ y, M.mem y P ∧ M.atPair f y z := by
        rintro ⟨y,hy,yz⟩
        exact fail ⟨y,hy,map_at fm yz⟩
      exact M.laws.empty_spec _ (e ▸ (hRead z).mpr ⟨zQ,no⟩)
    exact lt.2 (sym_bound ⟨f,fm,fi,onto⟩)
  obtain ⟨N,_,hN⟩ := finite_tagged_sum fp fH
  let test z y := (∃ x, z = M.ordered M.empty x ∧ M.atPair f x y) ∨ z = M.ordered M.one y
  obtain ⟨r,hr⟩ := M.relate N Q (push M.empty (push M.one (M.env f)))
    (fun s => (∃ x, s 0 = M.ordered (s 2) x ∧ M.atPair (s 4) x (s 1)) ∨
      s 0 = M.ordered (s 3) (s 1)) (by sets16410)
  change M.Rel N Q r test at hr
  have hOne (x) (h : M.mem (M.ordered M.one x) N) : M.mem x H := by
    rcases (hN _).mp h with ⟨y,hy,e⟩|⟨y,hy,e⟩
    · exact (M.succ_ne _ (ordered_inj e).1).elim
    · exact (ordered_inj e).2.symm ▸ hy
  obtain ⟨rm,read⟩ := Rel.map hr (fun z zN => by
    rcases (hN z).mp zN with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · refine ⟨_,(fm.2 _ hx).1,.inl ⟨x,rfl,(fm.2 _ hx).2⟩,?_⟩
      rintro w _ (⟨y,e,hy⟩|e)
      · obtain ⟨_,rfl⟩ := ordered_inj e
        exact (map_at fm hy).symm
      · exact (M.succ_ne _ (ordered_inj e).1.symm).elim
    · refine ⟨x,sub x hx,.inr rfl,?_⟩
      rintro w _ (⟨_,e,_⟩|e)
      · exact (M.succ_ne _ (ordered_inj e).1).elim
      · exact (ordered_inj e).2.symm)
  refine ⟨H,N,fH,hPos,hN,r,rm,?_ ,?_⟩
  · intro x y hx hy e
    have a := read x hx
    have b := e.symm ▸ read y hy
    rcases a with ⟨u,hxu,fu⟩|hxu <;> rcases b with ⟨v,hyv,fv⟩|hyv
    · have uv := fi _ _ (pair_domain fm fu).1 (pair_domain fm fv).1
        ((map_at fm fu).trans (map_at fm fv).symm)
      exact hxu.trans ((congrArg (M.ordered M.empty) uv).trans hyv.symm)
    · have h := hOne _ (hyv ▸ hy)
      exact (((hRead _).mp h).2 ⟨u,(pair_domain fm fu).1,fu⟩).elim
    · have h := hOne _ (hxu ▸ hx)
      exact (((hRead _).mp h).2 ⟨v,(pair_domain fm fv).1,fv⟩).elim
    · exact hxu.trans hyv.symm
  · intro z hz
    by_cases yes : ∃ y, M.mem y P ∧ M.atPair f y z
    · obtain ⟨y,hy,p⟩ := yes
      have yn := (hN _).mpr (.inl ⟨y,hy,rfl⟩)
      exact ⟨_,yn,map_at rm ((hr.2 _ _ yn hz).mpr (.inl ⟨y,rfl,p⟩))⟩
    · have zh := (hRead z).mpr ⟨hz,yes⟩
      have zn := (hN _).mpr (.inr ⟨z,zh,rfl⟩)
      exact ⟨_,zn,map_at rm ((hr.2 _ _ zn hz).mpr (.inr rfl))⟩

private theorem inh {x : M.obj} (h : x ≠ M.empty) : ∃ a, M.mem a x := by
  apply Classical.byContradiction
  intro no
  exact h (M.laws.ext _ _ fun x => ⟨fun hx => (no ⟨x,hx⟩).elim,fun hx =>
    (M.laws.empty_spec _ hx).elim⟩)

theorem radius_positive_slack (q r : Radius M) (le : r.le q) (notLe : ¬q.le r) :
    ∃ t s : Radius M, r.sum t s ∧ s.le q := by
  obtain ⟨P,Q,hP,hQ,l,no⟩ := cost_lt_of_radius_lt r q le notLe
  obtain ⟨H,N,⟨h,hh,eh⟩,hnon,tagN,nq⟩ := strict_card_complement
    (finite_radius_product r.numNat q.denNat hP) (finite_radius_product q.numNat r.denNat hQ) ⟨l,no⟩
  obtain ⟨E,hE⟩ := M.cartesian r.den q.den
  obtain ⟨e,he,ee⟩ := finite_radius_product r.denNat q.denNat hE
  obtain ⟨a,ha⟩ := inh r.denPos
  obtain ⟨b,hb⟩ := inh q.denPos
  obtain ⟨c,hc⟩ := inh hnon
  obtain ⟨f,fm,fi,fo⟩ := eh
  obtain ⟨g,gm,gi,go⟩ := ee
  have ep := (hE (M.ordered a b)).mpr ⟨a,b,ha,hb,rfl⟩
  let t : Radius M := ⟨h,e,hh,he,nonempty_set (fm.2 _ hc).1,nonempty_set (gm.2 _ ep).1⟩
  obtain ⟨s,sum⟩ := radius_sum_exists r t
  obtain ⟨L,R,T,D,hL,hR,hT,hD,eT,eD⟩ := radius_sum_costSum r t s sum
  obtain ⟨L',hL'⟩ := M.cartesian r.num E
  obtain ⟨L₀,hL₀⟩ := M.cartesian r.num r.den
  obtain ⟨L₁,hL₁⟩ := M.cartesian L₀ q.den
  obtain ⟨L₂,hL₂⟩ := M.cartesian P r.den
  obtain ⟨R',hR'⟩ := M.cartesian H r.den
  obtain ⟨N',hN'⟩ := M.cartesian N r.den
  obtain ⟨Q',hQ'⟩ := M.cartesian Q r.den
  have ee : M.Equinum E e := ⟨g,gm,gi,go⟩
  have eL := equinum_transitive (product_equinum hL hL' (eRefl _) (eSymm ee))
    (equinum_transitive (eSymm (product_associate hL₀ hE hL₁ hL')) (product_exchange_middle hL₀ hP hL₁ hL₂))
  have eR := product_equinum hR hR' (eSymm (show M.Equinum H h from ⟨f,fm,fi,fo⟩)) (eRefl _)
  have fL := finite_product hL (⟨_,r.numNat,eRefl _⟩) ⟨_,he,eRefl _⟩
  have fR := finite_product hR ⟨_,hh,eRefl _⟩ ⟨_,r.denNat,eRefl _⟩
  obtain ⟨T',_,hT'⟩ := finite_tagged_sum
    (by obtain ⟨k,hk,f⟩ := fL; exact ⟨k,hk,equinum_transitive (eSymm eL) f⟩)
    (by obtain ⟨k,hk,f⟩ := fR; exact ⟨k,hk,equinum_transitive (eSymm eR) f⟩)
  have numEq := equinum_transitive (eSymm eT)
    (equinum_transitive (tagged_equinum hT hT' eL eR)
      (equinum_transitive (eSymm (tagged_product_distribution tagN hL₂ hR' hN' hT'))
        (product_equinum hN' hQ' nq (eRefl _))))
  obtain ⟨Z,hZ⟩ := M.cartesian s.num q.den
  obtain ⟨Y,hY⟩ := M.cartesian q.num s.den
  obtain ⟨X,hX⟩ := M.cartesian Q' q.den
  obtain ⟨V,hV⟩ := M.cartesian Q E
  obtain ⟨B,hB⟩ := M.cartesian r.den E
  obtain ⟨W,hW⟩ := M.cartesian q.num B
  have bD := product_equinum hB hD (eRefl _) ee
  have eq := equinum_transitive (product_equinum hZ hX numEq (eRefl _))
    (equinum_transitive (product_associate hQ' hE hX hV)
      (equinum_transitive (product_associate hQ hB hV hW)
        (product_equinum hW hY (eRefl _) (equinum_transitive bD eD))))
  exact ⟨t,s,sum,Z,Y,hZ,hY,small_of_equinum eq⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.strict_card_complement
#print axioms IU16410.SINMetric.radius_positive_slack
