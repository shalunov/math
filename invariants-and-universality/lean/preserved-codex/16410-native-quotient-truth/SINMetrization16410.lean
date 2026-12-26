import SINRadiusSlack16410

/-! Original internal bi-invariant metrization. The single symmetric
weighted-word cut satisfies every clause of the original BiMetric,
including full open balls and one internally omega-indexed family at
each center, on the same group and topology. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem eRefl (A : M.obj) : M.Equinum A A :=
  antisymm (M.refl_bound A) (M.refl_bound A)

private theorem eSymm {A B : M.obj} (h : M.Equinum A B) : M.Equinum B A :=
  antisymm (sym_bound h) (small_of_equinum h)

private theorem tagged_two {a P : M.obj} (hP : M.Product M.two a P) : Tagged M a a P := by
  intro z
  constructor
  · intro hz
    obtain ⟨i,x,hi,hx,rfl⟩ := (hP _).mp hz
    rcases (M.mem_succ _ _).mp hi with p|rfl
    · rcases (M.mem_succ _ _).mp p with h|rfl
      · exact (M.laws.empty_spec _ h).elim
      · exact .inl ⟨x,hx,rfl⟩
    · exact .inr ⟨x,hx,rfl⟩
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact (hP _).mpr ⟨M.empty,x,(M.mem_succ _ _).mpr
        (.inl ((M.mem_succ _ _).mpr (.inr rfl))),hx,rfl⟩
    · exact (hP _).mpr ⟨M.one,x,(M.mem_succ _ _).mpr (.inr rfl),hx,rfl⟩

theorem dyadic_sum_le_prev {f i : M.obj} (D : DyadicDenominators M f) (hi : M.mem i M.omega)
    (r : Radius M) (sum : (dyadicRadius D (M.succ i) (M.laws.infinity.1.2 _ hi)).sum
      (dyadicRadius D (M.succ i) (M.laws.infinity.1.2 _ hi)) r) : r.le (dyadicRadius D i hi) := by
  let a := M.app f i
  let b := M.app f (M.succ i)
  obtain ⟨L,R,T,P,hL,hR,hT,hP,eT,eP⟩ := sum
  change M.Product M.one b L at hL
  change M.Product M.one b R at hR
  change M.Product b b P at hP
  obtain ⟨C,hC⟩ := M.cartesian M.two b
  have eC := tagged_equinum hT (tagged_two hC) (singleton_product_cardinal hL) (singleton_product_cardinal hR)
  obtain ⟨A,hA⟩ := M.cartesian r.num a
  obtain ⟨B,hB⟩ := M.cartesian M.one r.den
  obtain ⟨U,hU⟩ := M.cartesian C a
  obtain ⟨E,hE,eE⟩ := D.next i hi
  obtain ⟨V,hV⟩ := M.cartesian b E
  have ae := product_equinum hA hU (equinum_transitive (eSymm eT) eC) (eRefl a)
  have uv := product_regroup_middle hC hE hU hV
  have vp := product_equinum hV hP (eRefl b) eE
  have eq := equinum_transitive ae (equinum_transitive uv (equinum_transitive vp
    (equinum_transitive eP (eSymm (singleton_product_cardinal hB)))))
  exact ⟨A,B,hA,hB,small_of_equinum eq⟩

private theorem rel_domain {A B r x y : M.obj} {P : M.obj → M.obj → Prop}
    (h : M.Rel A B r P) (p : M.atPair r x y) : M.mem x A ∧ M.mem y B := by
  obtain ⟨u,v,hu,hv,e⟩ := h.1 _ p
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact ⟨hu,hv⟩

private theorem open_from_smaller {G : GroupCode M} {t U : M.obj}
    (h : GroupTopology G t) (smallNbh : ∀ y, M.mem y U →
      ∃ V, M.mem V t ∧ M.mem y V ∧ M.sub V U) : M.mem U t := by
  obtain ⟨S,rs⟩ := M.cut t (M.env U) (fun s => M.sub (s 0) (s 1)) (by sets16410)
  have eq : M.sUnion S = U := M.laws.ext _ _ fun y => (M.laws.union_spec _ _).trans
    ⟨fun ⟨V,hV,hy⟩ => ((rs V).mp hV).2 _ hy,fun hy => by
      obtain ⟨V,Vt,yV,VU⟩ := smallNbh y hy
      exact ⟨V,(rs V).mpr ⟨Vt,VU⟩,yV⟩⟩
  exact eq ▸ h.unions S (fun x hx => ((rs x).mp hx).1)

private theorem coded_balls (G : GroupCode M) {t basis powers d : M.obj}
    (h : MetrizableSIN G t) (B : NormalCubeBasis G t basis) (D : DyadicDenominators M powers)
    (read : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
      q.small d x y ↔ SymWordCut G basis powers x y q)
    (x : M.obj) (hx : M.mem x G.carrier) :
    ∃ S, ∀ q : Radius M, ∃ i U, M.mem i M.omega ∧ M.mem U t ∧
      (∀ y, M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y) ∧
      ∀ y, M.mem y U ↔ M.atPair S y i := by
  obtain ⟨P,hP⟩ := M.cartesian M.omega M.omega
  obtain ⟨f,fm,fi⟩ := M.omega_square hP
  obtain ⟨S,hS⟩ := M.relate G.carrier M.omega (push f (push x (M.env d)))
    (fun s => ∃ a b u k, u = M.ordered a b ∧ k = M.ordered (s 3) (s 0) ∧
      M.atPair (s 2) u (s 1) ∧ M.atPair (s 4) k u) (by sets16410)
  change M.Rel G.carrier M.omega S (fun y i => ∃ a b u k,
    u = M.ordered a b ∧ k = M.ordered x y ∧ M.atPair f u i ∧ M.atPair d k u) at hS
  refine ⟨S,fun q => ?_⟩
  let p := M.ordered q.num q.den
  have pP : M.mem p P := (hP p).mpr ⟨q.num,q.den,q.numNat,q.denNat,rfl⟩
  let i := M.app f p
  have iω := (fm.2 p pP).1
  obtain ⟨U,hU⟩ := M.cut G.carrier (push x (push q.num (push q.den (M.env d))))
    (fun s => ∃ a b, a = M.ordered (s 1) (s 0) ∧ b = M.ordered (s 2) (s 3) ∧
      M.atPair (s 4) a b) (by sets16410)
  have ch (y) : M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y := (hU y).trans
    (and_congr_right fun _ => ⟨fun ⟨_,_,rfl,rfl,u⟩ => u,fun u => ⟨_,_,rfl,rfl,u⟩⟩)
  have Ut : M.mem U t := by
    refine open_from_smaller h.toGroupTopology ?_
    intro y hy
    obtain ⟨hyC,sl⟩ := (ch y).mp hy
    obtain ⟨r,le,nle,lr⟩ := symmetric_word_cut_rounded G q ((read x y hx hyC q).mp sl)
    obtain ⟨s,z,sum,leq⟩ := radius_positive_slack q r le nle
    -- Choose the center's dyadic neighborhood afresh with both orientations.
    obtain ⟨j,jω,_,lt,no⟩ := dyadic_radius_coinitial D M.laws.infinity.1.1 s
    obtain ⟨W,Wt,yW,sect⟩ := entourage_open_section G h B hyC jω
    refine ⟨W,Wt,yW,fun w ww => ?_⟩
    obtain ⟨wC,edge⟩ := (sect w).mp ww
    have rev := ((entourage_symmetries G B).1 j y w jω hyC wC).mp edge
    have both : SymWordCut G basis powers y w s :=
      ⟨word_cut_of_single_edge G B D jω (product_mem G (inverse_mem G hyC) wC) s edge lt no,
        word_cut_of_single_edge G B D jω (product_mem G (inverse_mem G wC) hyC) s rev lt no⟩
    have hi := symmetric_word_cut_triangle G B hx hyC wC r s z sum lr both
    exact (ch w).mpr ⟨wC,(read x w hx wC q).mpr (symmetric_word_cut_upper G z q leq hi)⟩
  refine ⟨i,U,iω,Ut,ch,fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨hyC,hy'⟩ := (ch y).mp hy
    exact (hS.2 y i hyC iω).mpr ⟨q.num,q.den,p,_,rfl,rfl,(fm.2 p pP).2,hy'⟩
  · intro hit
    have hyC := (rel_domain hS hit).1
    obtain ⟨a,b,u,k,rfl,rfl,ui,de⟩ := (hS.2 y i hyC iω).mp hit
    have eq := fi _ _ (pair_domain fm ui).1 pP (map_at fm ui)
    exact (ch y).mpr ⟨hyC,Eq.mp (congrArg (M.atPair d (M.ordered x y)) eq) de⟩

/-- Birkhoff--Kakutani for the actual group code of §16.4.10. This
inhabits precisely MetricInputs.metrize, but not isometricHost. -/
theorem original_sin_metrization (G : GroupCode M) (t : M.obj)
    (h : MetrizableSIN G t) : ∃ d, BiMetric G t d := by
  obtain ⟨f,B,base⟩ := normal_cube_basis_full G t h
  obtain ⟨powers,D⟩ := dyadic_denominators (M := M)
  obtain ⟨d,read⟩ := symmetric_word_cut_graph G f powers
  refine ⟨d,⟨h.toGroupTopology,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩⟩
  · intro x y hx hy
    exact ⟨twoRadius M,(read x y hx hy _).mpr
      ⟨pair_cut_at_two G B base D hx hy,pair_cut_at_two G B base D hy hx⟩⟩
  · intro x y hx hy q r le p
    exact (read x y hx hy r).mpr (symmetric_word_cut_upper G q r le ((read x y hx hy q).mp p))
  · intro x y hx hy q p
    obtain ⟨r,le,nle,h⟩ := symmetric_word_cut_rounded G q ((read x y hx hy q).mp p)
    exact ⟨r,le,nle,(read x y hx hy r).mpr h⟩
  · intro x hx r
    have eq : difference G x x = G.id := (G.inv_law x hx).1
    have c := word_cut_identity G f powers r
    exact (read x x hx hx r).mpr ⟨eq.symm ▸ c,eq.symm ▸ c⟩
  · intro x y hx hy n
    obtain ⟨i,hi,notMem⟩ := entourage_separates G h B hx hy n
    let q := dyadicRadius D (M.succ i) (M.laws.infinity.1.2 i hi)
    obtain ⟨r,rs⟩ := radius_sum_exists q q
    refine ⟨q,r,rs,fun hh => ?_⟩
    have big := symmetric_word_cut_upper G r (dyadicRadius D i hi) (dyadic_sum_le_prev D hi r rs)
      ((read x y hx hy r).mp hh)
    exact notMem (word_cut_dyadic_contract G B D hi big.1)
  · intro x y hx hy r p
    exact (read y x hy hx r).mpr (and_comm.mp ((read x y hx hy r).mp p))
  · intro x y z hx hy hz q r s sum xy yz
    exact (read x z hx hz s).mpr (symmetric_word_cut_triangle G B hx hy hz q r s sum
      ((read x y hx hy q).mp xy) ((read y z hy hz r).mp yz))
  · intro a x y ha hx hy r
    have H := word_cut_biinvariance G (powers := powers) B ha hx hy r
    have K := word_cut_biinvariance G (powers := powers) B ha hy hx r
    exact (read x y hx hy r).trans ((show SymWordCut G f powers x y r ↔
      SymWordCut G f powers (G.prod a x) (G.prod a y) r from
      ⟨fun p => ⟨H.1.mp p.1,K.1.mp p.2⟩,fun p => ⟨H.1.mpr p.1,K.1.mpr p.2⟩⟩).trans
      (read _ _ (product_mem G ha hx) (product_mem G ha hy) r).symm)
  · intro a x y ha hx hy r
    have H := word_cut_biinvariance G (powers := powers) B ha hx hy r
    have K := word_cut_biinvariance G (powers := powers) B ha hy hx r
    exact (read x y hx hy r).trans ((show SymWordCut G f powers x y r ↔
      SymWordCut G f powers (G.prod x a) (G.prod y a) r from
      ⟨fun p => ⟨H.2.mp p.1,K.2.mp p.2⟩,fun p => ⟨H.2.mpr p.1,K.2.mpr p.2⟩⟩).trans
      (read _ _ (product_mem G hx ha) (product_mem G hy ha) r).symm)
  · intro x hx
    exact coded_balls G h B D read x hx
  · intro x hx U Ut xU
    obtain ⟨i,hi,below⟩ := entourage_cofinal G h B hx Ut xU
    exact ⟨dyadicRadius D i hi,fun y hy p => below y hy
      (word_cut_dyadic_contract G B D hi ((read x y hx hy _).mp p).1)⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.dyadic_sum_le_prev
#print axioms IU16410.SINMetric.original_sin_metrization
