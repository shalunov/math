import SINWeightConj16410

/-! Bind an actual all-pairs rational cut graph on the original carrier.
Give the full group at level zero, so this gauge is finite on arbitrary
components. Its positive cuts contain open neighborhoods of the center.
A metric still needs contraction, concatenation, rounding and the
open-ball assertion away from the center. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem normalize_zero {G : GroupCode M} {t f : M.obj}
    (h : MetrizableSIN G t) (B : NormalCubeBasis G t f) :
    ∃ F, NormalCubeBasis G t F ∧ M.app F M.empty = G.carrier := by
  let test (n U : M.obj) := (n = M.empty ∧ U = G.carrier) ∨
    (n ≠ M.empty ∧ M.atPair f n U)
  obtain ⟨r,hr⟩ := M.relate M.omega t (push M.empty (push G.carrier (M.env f)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ (s 0 ≠ s 2 ∧ M.atPair (s 4) (s 0) (s 1)))
    (by sets16410)
  change M.Rel M.omega t r test at hr
  obtain ⟨F,FM,read⟩ := select hr (fun n hn => by
    by_cases z : n = M.empty
    · exact ⟨_,h.univ,.inl ⟨z,rfl⟩⟩
    · exact ⟨_,(B.map.2 _ hn).1,.inr ⟨z,(B.map.2 _ hn).2⟩⟩)
  have zero : M.app F M.empty = G.carrier :=
    (read _ M.laws.infinity.1.1).elim And.right (fun h => (h.1 rfl).elim)
  have same (n) (hn : M.mem n M.omega) (ne : n ≠ M.empty) : M.app F n = M.app f n :=
    (read n hn).elim (fun h => (ne h.1).elim) (fun h => (map_at B.map h.2).symm)
  have ss (n) (hn : M.mem n M.omega) :
      M.app F (M.succ n) = M.app f (M.succ n) :=
    same (M.succ n) (M.laws.infinity.1.2 _ hn) (M.succ_ne n)
  refine ⟨F,⟨FM,?_ ,?_ ,?_ ,?_ ,?_⟩,zero⟩
  · intro n hn
    by_cases z : n = M.empty
    · rw [z,zero]
      exact G.unit_mem
    · rw [same n hn z]
      exact B.identity n hn
  · intro n hn
    by_cases z : n = M.empty
    · rw [z,zero]
      exact fun _ hx => inverse_mem G hx
    · rw [same n hn z]
      exact B.symmetric n hn
  · intro n hn
    by_cases z : n = M.empty
    · rw [z,zero]
      exact fun g x hg hx => conjugate_mem G hg hx
    · rw [same n hn z]
      exact B.normal n hn
  · intro n hn
    rw [ss n hn]
    by_cases z : n = M.empty
    · rw [z,zero]
      have sub := h.subsets _ (B.map.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)).1
      exact ⟨sub,fun x y z hx hy hz => product_mem G (product_mem G (sub x hx) (sub y hy)) (sub z hz)⟩
    · rw [same n hn z]
      exact B.next n hn
  · intro U hU
    obtain ⟨n,hn,sub⟩ := B.cofinal U hU
    refine ⟨M.succ n,M.laws.infinity.1.2 _ hn,?_⟩
    rw [ss n hn]
    exact fun x h => sub x ((B.next n hn).1 x h)

theorem normal_cube_basis_full (G : GroupCode M) (t : M.obj) (h : MetrizableSIN G t) :
    ∃ f, NormalCubeBasis G t f ∧ M.app f M.empty = G.carrier := by
  obtain ⟨f,B⟩ := normal_cube_basis G t h
  exact normalize_zero h B

private def RawDifference (M : ZFCModel.{0}) (m v x y z : M.obj) : Prop :=
  ∃ ix p, M.atPair v x ix ∧ p = M.ordered ix y ∧ M.atPair m p z

private theorem dRawDifference (M : ZFCModel.{0}) (m v x y z : Nat) :
    M.D (fun s => RawDifference M (s m) (s v) (s x) (s y) (s z)) := by
  unfold RawDifference
  sets16410

private theorem raw_difference (G : GroupCode M) {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    RawDifference M G.mul G.inv x y z ↔ difference G x y = z := by
  obtain ⟨P,hP,f⟩ := G.binary
  constructor
  · rintro ⟨ix,_,h,rfl,k⟩
    have e := map_at G.unary h
    subst ix
    exact map_at f k
  · rintro rfl
    exact ⟨_,_,(G.unary.2 _ hx).2,rfl,
      (f.2 _ ((hP _).mpr ⟨_,_,inverse_mem G hx,hy,rfl⟩)).2⟩

theorem pair_cut_graph (G : GroupCode M) (basis powers : M.obj) :
    ∃ d, ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
      q.small d x y ↔ WordCut M M.empty M.omega G.carrier G.mul G.id basis powers
        (difference G x y) q.num q.den := by
  obtain ⟨W,read⟩ := word_cut_graph G basis powers
  obtain ⟨P,hP⟩ := M.cartesian G.carrier G.carrier
  obtain ⟨Q,hQ⟩ := M.cartesian M.omega M.omega
  obtain ⟨d,hd⟩ := M.relate P Q (push G.mul (push G.inv (M.env W)))
    (fun s => ∃ x y z, s 0 = M.ordered x y ∧ RawDifference M (s 2) (s 3) x y z ∧ M.atPair (s 4) z (s 1))
    (by
      apply D.some
      apply D.some
      apply D.some
      exact (D.orderedEq M 3 2 1).both ((dRawDifference M 8 9 2 1 0).both (D.atPair M 10 0 4)))
  refine ⟨d,fun x y hx hy q => ?_⟩
  have p := (hP _).mpr ⟨x,y,hx,hy,rfl⟩
  have r := (hQ _).mpr ⟨q.num,q.den,q.numNat,q.denNat,rfl⟩
  refine (hd.2 _ _ p r).trans ?_
  constructor
  · rintro ⟨X,Y,z,e,hh,hit⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    have eq := (raw_difference G hx hy).mp hh
    subst z
    exact (read _ (product_mem G (inverse_mem G hx) hy) q).mp hit
  · intro c
    exact ⟨x,y,_,rfl,(raw_difference G hx hy).mpr rfl,
      (read _ (product_mem G (inverse_mem G hx) hy) q).mpr c⟩

/-- Every positive cut contains a genuine open neighborhood of its
center, even though openness of the whole cut is not yet asserted. -/
theorem pair_cut_contains_open (G : GroupCode M) {t basis powers : M.obj} (h : MetrizableSIN G t)
    (B : NormalCubeBasis G t basis) (D : DyadicDenominators M powers)
    {x : M.obj} (hx : M.mem x G.carrier) (q : Radius M) :
    ∃ U, M.mem U t ∧ M.mem x U ∧ ∀ y, M.mem y U →
      WordCut M M.empty M.omega G.carrier G.mul G.id basis powers
        (difference G x y) q.num q.den := by
  obtain ⟨n,hn,_,yes,no⟩ := dyadic_radius_coinitial D M.laws.infinity.1.1 q
  obtain ⟨U,Ut,xU,char⟩ := entourage_open_section G h B hx hn
  refine ⟨U,Ut,xU,fun y hU => ?_⟩
  obtain ⟨hy,edge⟩ := (char y).mp hU
  exact word_cut_of_single_edge G B D hn (product_mem G (inverse_mem G hx) hy) q edge yes no

private theorem swap_product {A B P Q : M.obj} (hp : M.Product A B P) (hq : M.Product B A Q) :
    M.Equinum P Q := by
  let test := fun x y => ∃ a b, x = M.ordered a b ∧ y = M.ordered b a
  have side (A B P Q : M.obj) (hP : M.Product A B P) (hQ : M.Product B A Q) :
      M.AtMost P Q := by
    obtain ⟨r,hr⟩ := M.relate P Q (M.env A)
      (fun s => ∃ a b, s 0 = M.ordered a b ∧ s 1 = M.ordered b a) (by sets16410)
    change M.Rel P Q r test at hr
    refine disjoint_codes hr (fun x hx => ?_) ?_
    · obtain ⟨a,b,ha,hb,rfl⟩ := (hP x).mp hx
      exact ⟨_,(hQ _).mpr ⟨b,a,hb,ha,rfl⟩,a,b,rfl,rfl⟩
    · rintro _ _ y _ _ _ ⟨a,b,rfl,e⟩ ⟨c,d,rfl,f⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (e.symm.trans f)
      rfl
  exact antisymm (side A B P Q hp hq) (side B A Q P hq hp)

def twoRadius (M : ZFCModel.{0}) : Radius M :=
  ⟨M.two,M.one,M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1),
    M.laws.infinity.1.2 _ M.laws.infinity.1.1,M.succ_ne M.one,M.succ_ne M.empty⟩

theorem pair_cut_at_two (G : GroupCode M) {t basis powers : M.obj}
    (B : NormalCubeBasis G t basis) (base : M.app basis M.empty = G.carrier)
    (D : DyadicDenominators M powers) {x y : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    WordCut M M.empty M.omega G.carrier G.mul G.id basis powers
      (difference G x y) (twoRadius M).num (twoRadius M).den := by
  have zat := M.laws.infinity.1.1
  have oat : M.mem M.one M.omega := M.laws.infinity.1.2 _ zat
  have tat : M.mem M.two M.omega := M.laws.infinity.1.2 _ oat
  let q := twoRadius M
  have dxy := product_mem G (inverse_mem G hx) hy
  refine word_cut_of_single_edge G B D zat dxy q (base.symm ▸ dxy) ?_ ?_
  · have first : M.app powers M.empty = M.one := D.first
    obtain ⟨A,hA⟩ := M.cartesian M.one M.one
    obtain ⟨B,hB⟩ := M.cartesian M.two M.one
    obtain ⟨C,hC⟩ := M.cartesian M.one M.two
    have eA := singleton_product_cardinal hA
    have fB := ZFCModel.trans (sym_bound (singleton_product_cardinal hC)) (sym_bound (swap_product hB hC))
    change ∃ P Q, M.Product M.one M.one P ∧ M.Product M.two (M.app powers M.empty) Q ∧ M.AtMost P Q
    rw [first]
    exact ⟨A,B,hA,hB,ZFCModel.trans (small_of_equinum eA)
      (ZFCModel.trans (sub_bound (fun i hi => (M.mem_succ M.one i).mpr (.inl hi))) fB)⟩
  · intro le
    obtain ⟨P,Q,hP,hQ,k⟩ := le
    change M.Product M.two (M.app powers M.empty) P at hP
    change M.Product M.one M.one Q at hQ
    rw [D.first] at hP
    obtain ⟨C,hC⟩ := M.cartesian M.one M.two
    have fromTwo := ZFCModel.trans (sym_bound (singleton_product_cardinal hC)) (sym_bound (swap_product hP hC))
    have toOne := small_of_equinum (singleton_product_cardinal hQ)
    exact smaller (M.finite_card tat) ((M.mem_succ M.one M.one).mpr (.inr rfl))
      (ZFCModel.trans fromTwo (ZFCModel.trans k toOne))

end IU16410.SINMetric

#print axioms IU16410.SINMetric.normal_cube_basis_full
#print axioms IU16410.SINMetric.pair_cut_graph
#print axioms IU16410.SINMetric.pair_cut_contains_open

#print axioms IU16410.SINMetric.pair_cut_at_two
