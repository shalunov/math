import SINPairCut16410

/-! Symmetrize the actual same-model weighted-word cut. This yields a
single internal code with true finite, diagonal, symmetric, and both
translation clauses of the original BiMetric, plus an actual open
neighborhood of every center inside every positive cut. The strict
triangle, contraction, rounding and global balls remain open. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3700000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}} {G : GroupCode M}

private theorem bothCongr {p q r s : Prop} (h : p ↔ q) (k : r ↔ s) :
    p ∧ r ↔ q ∧ s := ⟨fun a => ⟨h.mp a.1,k.mp a.2⟩,fun a => ⟨h.mpr a.1,k.mpr a.2⟩⟩

private theorem raw_symmetrize (d : M.obj) :
    ∃ s, ∀ x y : M.obj, ∀ q : Radius M,
      q.small s x y ↔ q.small d x y ∧ q.small d y x := by
  obtain ⟨s,read⟩ := M.cut d (M.env d)
    (fun E => ∃ p r x y b, E 0 = M.ordered p r ∧ p = M.ordered x y ∧ b = M.ordered y x ∧
      M.atPair (E 1) b r) (by sets16410)
  refine ⟨s,fun x y q => (read (M.ordered (M.ordered x y) (M.ordered q.num q.den))).trans ?_⟩
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨p,r,X,Y,b,eq,ep,rfl,hb⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    obtain ⟨rfl,rfl⟩ := ordered_inj ep
    exact hb
  · intro hs
    exact ⟨_,_,x,y,_,rfl,rfl,rfl,hs⟩

def SymWordCut (G : GroupCode M) (f powers x y : M.obj) (q : Radius M) : Prop :=
  WordCut M M.empty M.omega G.carrier G.mul G.id f powers (difference G x y) q.num q.den ∧
  WordCut M M.empty M.omega G.carrier G.mul G.id f powers (difference G y x) q.num q.den

theorem symmetric_word_cut_graph (G : GroupCode M) (f powers : M.obj) :
    ∃ d, ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
      q.small d x y ↔ SymWordCut G f powers x y q := by
  obtain ⟨d,read⟩ := pair_cut_graph G f powers
  obtain ⟨s,symm⟩ := raw_symmetrize d
  exact ⟨s,fun x y hx hy q => (symm x y q).trans (bothCongr (read x y hx hy q) (read y x hy hx q))⟩

/-- The cut's already-proved same-carrier clauses. This is strictly
weaker than BiMetric: it does not have triangle, upper, rounded,
separates, whole-ball openness/numbering or basis. -/
structure PartialMetricCut (G : GroupCode M) (t d : M.obj) : Prop where
  topology : GroupTopology G t
  finite : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∃ q : Radius M, q.small d x y
  diag : ∀ x, M.mem x G.carrier → ∀ q : Radius M, q.small d x x
  symm : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d y x
  left : ∀ a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d (G.prod a x) (G.prod a y)
  right : ∀ a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d (G.prod x a) (G.prod y a)
  centered : ∀ x, M.mem x G.carrier → ∀ q : Radius M, ∃ U, M.mem U t ∧ M.mem x U ∧
    ∀ y, M.mem y U → q.small d x y

theorem partial_metric_cut (G : GroupCode M) (t : M.obj) (h : MetrizableSIN G t) :
    ∃ d, PartialMetricCut G t d := by
  obtain ⟨f,B,base⟩ := normal_cube_basis_full G t h
  obtain ⟨D,pow⟩ := dyadic_denominators (M := M)
  obtain ⟨d,read⟩ := symmetric_word_cut_graph G f D
  refine ⟨d,⟨h.toGroupTopology,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩⟩
  · intro x y hx hy
    exact ⟨twoRadius M,(read x y hx hy _).mpr
      ⟨pair_cut_at_two G B base pow hx hy,pair_cut_at_two G B base pow hy hx⟩⟩
  · intro x hx r
    have eq : difference G x x = G.id := (G.inv_law x hx).1
    have c := word_cut_identity G f D r
    exact (read x x hx hx r).mpr ⟨eq.symm ▸ c,eq.symm ▸ c⟩
  · intro x y hx hy r
    exact (read x y hx hy r).trans (and_comm.trans (read y x hy hx r).symm)
  · intro a x y ha hx hy r
    have H := word_cut_biinvariance G (powers := D) B ha hx hy r
    have K := word_cut_biinvariance G (powers := D) B ha hy hx r
    exact (read x y hx hy r).trans ((bothCongr H.1 K.1).trans
      (read _ _ (product_mem G ha hx) (product_mem G ha hy) r).symm)
  · intro a x y ha hx hy r
    have H := word_cut_biinvariance G (powers := D) B ha hx hy r
    have K := word_cut_biinvariance G (powers := D) B ha hy hx r
    exact (read x y hx hy r).trans ((bothCongr H.2 K.2).trans
      (read _ _ (product_mem G hx ha) (product_mem G hy ha) r).symm)
  · intro x hx r
    obtain ⟨n,hn,_,lt,notLe⟩ := dyadic_radius_coinitial pow M.laws.infinity.1.1 r
    obtain ⟨U,Ut,xU,sec⟩ := entourage_open_section G h B hx hn
    refine ⟨U,Ut,xU,fun y hy => ?_⟩
    obtain ⟨yc,p⟩ := (sec y).mp hy
    have p' := (entourage_symmetries G B).1 n x y hn hx yc |>.mp p
    exact (read x y hx yc r).mpr
      ⟨word_cut_of_single_edge G B pow hn (product_mem G (inverse_mem G hx) yc) r p lt notLe,
        word_cut_of_single_edge G B pow hn (product_mem G (inverse_mem G yc) hx) r p' lt notLe⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.symmetric_word_cut_graph
#print axioms IU16410.SINMetric.partial_metric_cut
