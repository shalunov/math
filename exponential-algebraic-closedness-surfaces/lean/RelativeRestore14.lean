module
public import Frontier12

@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path.Relative

variable {n r k : ℕ}

/-- Restrict an integral character (or additive row) to the free coordinates. -/
def pulledRow (a : Row n) (D : Rows n r) : Row r :=
  let B : Rows 1 n := fun _ => a
  (B * D) 0

theorem lin_restore (a : Row n) (D : Rows n r) (b : Vec n) (p : Point r) :
    lin a (restore D b p).1 = lin a b + lin (pulledRow a D) p.1 := by
  have he := congrFun (add_comp (fun _ => a : Rows 1 n) D p.1) 0
  change lin (pulledRow a D) p.1 = lin a (addMap D p.1) at he
  rw [he]
  simp [restore,lin,mul_add,Finset.sum_add_distrib]

theorem chi_restore (a : Row n) (D : Rows n r) (b : Vec n) (p : Point r) (ht : Torus p.2) :
    chi a (restore D b p).2 = Complex.exp (lin a b) * chi (pulledRow a D) p.2 := by
  have he := congrFun (mon_comp (fun _ => a : Rows 1 n) D ht) 0
  change chi (pulledRow a D) p.2 = chi a (monMap D p.2) at he
  rw [he,← chi_expo]
  simp [restore,chi,mul_zpow,Finset.prod_mul_distrib]

/-- Additive freeness of the specialized curve in quotient coordinates implies the
    matching exponential value for *every* constant original row, without any
    height bound on accidental relations in the fiber. -/
theorem frozen_restore_image {W : Set (Point r)} {o : Point r}
    (D : Rows n r) (b : Vec n)
    (ht : ∀ p ∈ W, Torus p.2)
    (ha : ∀ (a : Row r), a ≠ 0 → ∀ c : ℂ, ∃ p ∈ W, lin a p.1 ≠ c) :
    Frozen (restore D b '' W) (restore D b o) := by
  intro a hac
  have hz : pulledRow a D = 0 := by
    by_contra hn
    obtain ⟨p,hp,hp'⟩ := ha _ hn (lin (pulledRow a D) o.1)
    apply hp'
    exact add_left_cancel (by simpa only [lin_restore] using hac _ ⟨p,hp,rfl⟩)
  rintro _ ⟨p,hp,rfl⟩
  rw [chi_restore a D b p (ht p hp),lin_restore,hz]
  simp [chi,lin]

/-- A nonconstant character on the specialized quotient cannot become a constant
    original character with moving additive row. This is the inverse character
    implication needed for the surviving non-binomial factor (rank at least two). -/
theorem noExtra_restore_image {W : Set (Point r)} {o : Point r}
    (D : Rows n r) (b : Vec n)
    (ht : ∀ p ∈ W, Torus p.2)
    (hm : ∀ (a : Row r), a ≠ 0 → ∀ c : ℂ, ∃ p ∈ W, chi a p.2 ≠ c) :
    NoExtra (restore D b '' W) (restore D b o) := by
  intro a c hc
  have hz : pulledRow a D = 0 := by
    by_contra hn
    obtain ⟨p,hp,hp'⟩ := hm _ hn (c / Complex.exp (lin a b))
    apply hp'
    apply (eq_div_iff (Complex.exp_ne_zero _)).mpr
    rw [mul_comm,← chi_restore _ _ _ _ (ht p hp)]
    exact hc _ ⟨p,hp,rfl⟩
  rintro _ ⟨p,hp,rfl⟩
  simp only [lin_restore,hz]
  simp [lin]

/-- If a polynomial vanishes on a nonempty principal open of an irreducible W,
    it vanishes on all of W. Stated for the paper's point-set definitions. -/
theorem extend_zero {W : Set (Point r)} {g t : (Coord r → ℂ) → ℂ}
    (hi : Irred W) (hg : Poly g) (ht : Poly t)
    (hne : ∃ p ∈ W, g (coords p) ≠ 0)
    (hz : ∀ p ∈ W, g (coords p) ≠ 0 → t (coords p) = 0) :
    ∀ p ∈ W, t (coords p) = 0 := by
  obtain ⟨p,hp,hp'⟩ := hne
  apply (hi.2 g t hg ht ?_).resolve_left (fun h => hp' (h p hp))
  intro x hx
  by_cases h : g (coords x) = 0
  · rw [h,zero_mul]
  rw [hz x hx h,mul_zero]

/-- A generic factor's nonempty principal open mapping into the original closed
    variety suffices: every point in its closure after restoration lies there. -/
theorem restore_image_subset_closed {W : Set (Point r)} {V : Set (Point n)}
    {g : (Coord r → ℂ) → ℂ} (D : Rows n r) (b : Vec n)
    (hi : Irred W) (ht : ∀ p ∈ W, Torus p.2) (hc : ClosedG V)
    (hg : Principal W (fun p => restore D b p ∈ V) g) : restore D b '' W ⊆ V := by
  rintro _ ⟨p,hp,rfl⟩
  apply hc.2
  · exact fun i => mul_ne_zero (expo_torus b i) (mon_torus D (ht p hp) i)
  intro f hf hz
  obtain ⟨t,s,hpoly,_,he⟩ := clear_restore D b hf
  have hzero : ∀ x ∈ W, g (coords x) ≠ 0 → t (coords x) = 0 := by
    intro x hx hn
    rw [← (he x (ht x hx)).2]
    exact mul_eq_zero_of_left (hz _ (hg.2.2 x hx hn)) _
  have he' := extend_zero hi hg.1 hpoly hg.2.1 hzero p hp
  exact (mul_eq_zero.mp ((he p (ht p hp)).2.trans he')).resolve_right (he p (ht p hp)).1


/-- Closedness of the original fiber. There is no generic-point restriction here. -/
theorem above_closed {V : Set (Point n)} (hc : ClosedG V) (A : Rows k n) (u : Point k) :
    ClosedG (above V A u) := by
  refine ⟨fun p hp => hc.1 p hp.1,?_⟩
  intro p hp h
  refine ⟨hc.2 p hp (fun f hf hz => h f hf (fun x hx => hz x hx.1)),?_⟩
  have hcoords (i : Coord k) : coords (pairMap A p) i = coords u i := by
    obtain ⟨t,s,ht,_,he⟩ := clear_pair A ((Poly.x i).sub (Poly.c (coords u i)))
    have hh : t (coords p) = 0 := h t ht (fun x hx => by
      rw [← (he x (hc.1 x hx.1)).2]
      rw [hx.2,sub_self,zero_mul])
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((he p hp).2.trans hh)).resolve_right (he p hp).1)
  exact Prod.ext (funext fun i => hcoords (.inl i)) (funext fun i => hcoords (.inr i))

/-- The paper's open condition on the surviving factor implies containment of the
    whole restored factor in the graph fiber and nonvanishing of the requested f
    somewhere on it, exactly as required by Component. -/
theorem restore_from_principal {W : Set (Point r)} {V : Set (Point n)}
    {g : (Coord r → ℂ) → ℂ} {f : (Coord n → ℂ) → ℂ}
    (D : Rows n r) (b : Vec n) (A : Rows k n) (u : Vec k)
    (hi : Irred W) (ht : ∀ p ∈ W, Torus p.2) (hc : ClosedG V)
    (hg : Principal W (fun p => restore D b p ∈ above V A (graph u) ∧
      f (coords (restore D b p)) ≠ 0) g) :
    (restore D b '' W ⊆ above V A (graph u)) ∧
      ∃ p ∈ restore D b '' W, f (coords p) ≠ 0 := by
  constructor
  · exact restore_image_subset_closed D b hi ht (above_closed hc A (graph u))
      ⟨hg.1,hg.2.1,fun p hp hn => (hg.2.2 p hp hn).1⟩
  obtain ⟨p,hp,hn⟩ := hg.2.1
  exact ⟨_,⟨p,hp,rfl⟩,(hg.2.2 p hp hn).2⟩

theorem restore_image_irred {W : Set (Point r)} (D : Rows n r) (b : Vec n)
    (hi : Irred W) (ht : ∀ p ∈ W, Torus p.2) : Irred (restore D b '' W) := by
  refine ⟨hi.1.image _,?_⟩
  intro f g hf hg hfg
  obtain ⟨s,t,hs,_,he⟩ := clear_restore D b hf
  obtain ⟨v,w,hv,_,he'⟩ := clear_restore D b hg
  have h : ∀ p ∈ W, s (coords p) * v (coords p) = 0 := by
    intro p hp
    rw [← (he p (ht p hp)).2,← (he' p (ht p hp)).2,mul_mul_mul_comm,
      hfg _ ⟨p,hp,rfl⟩,zero_mul]
  rcases hi.2 s v hs hv h with h|h
  · left
    rintro _ ⟨p,hp,rfl⟩
    exact (mul_eq_zero.mp ((he p (ht p hp)).2.trans (h p hp))).resolve_right (he p (ht p hp)).1
  right
  rintro _ ⟨p,hp,rfl⟩
  exact (mul_eq_zero.mp ((he' p (ht p hp)).2.trans (h p hp))).resolve_right (he' p (ht p hp)).1


/-- Matching regular functions agree on the entire torus-relative polynomial closure. -/
theorem regular_agreement {U : Set (Point n)} {p : Point n}
    (ht : ∀ q ∈ U, Torus q.2) (hp : Torus p.2)
    (h : ∀ f, Poly f → (∀ q ∈ U, f (coords q) = 0) → f (coords p) = 0)
    {F G : Point n → ℂ} (hF : RegularFn F) (hG : RegularFn G)
    (e : ∀ q ∈ U, F q = G q) : F p = G p := by
  obtain ⟨a,s,ha,hs,he⟩ := hF
  obtain ⟨b,t,hb,ht',hg⟩ := hG
  let P := fun z => a z * t z - b z * s z
  have hP : Poly P := (ha.mul ht').sub (hb.mul hs)
  have hp' := h P hP (fun q hq => by
    dsimp [P]
    rw [← (he q (ht q hq)).2,← (hg q (ht q hq)).2,e q hq]
    ring)
  change a (coords p) * t (coords p) - b (coords p) * s (coords p) = 0 at hp'
  rw [← (he p hp).2,← (hg p hp).2] at hp'
  apply mul_right_cancel₀ (mul_ne_zero (he p hp).1 (hg p hp).1)
  linear_combination hp'

/-- The quotient really retracts the affine restored locus: no choice of logarithm. -/
theorem pair_restore (S : Rows r n) (D : Rows n r) (b : Vec n)
    (hSD : S*D = 1) (hb : addMap S b = 0) (q : Point r) (hq : Torus q.2) :
    pairMap S (restore D b q) = q := by
  have row (i : Fin r) : pulledRow (S i) D = (1 : Rows r r) i := by
    change (S*D) i = _
    rw [hSD]
  apply Prod.ext
  · funext i
    change lin (S i) (restore D b q).1 = _
    rw [lin_restore,show lin (S i) b = 0 from congrFun hb i,zero_add,row]
    exact congrFun (EAC.add_one q.1) i
  funext i
  change chi (S i) (restore D b q).2 = _
  rw [chi_restore _ _ _ _ hq,show lin (S i) b = 0 from congrFun hb i,
    Complex.exp_zero,one_mul,row]
  exact congrFun (mon_one q.2) i

theorem restore_after_pair (D : Rows n r) (b : Vec n) (S : Rows r n)
    (p : Point n) (hp : Torus p.2) :
    restore (D*S) b p = restore D b (pairMap S p) := by
  simp [restore,pairMap,add_comp,mon_comp _ _ hp]

/-- The affine monomial restoration of a closed surviving quotient factor is
    closed in the ambient group. This is stronger than closure of its image. -/
theorem closed_restore_image {W : Set (Point r)} (hc : ClosedG W)
    (S : Rows r n) (D : Rows n r) (b : Vec n)
    (hSD : S*D = 1) (hb : addMap S b = 0) : ClosedG (restore D b '' W) := by
  let U := restore D b '' W
  have ht (p : Point n) (hp : p ∈ U) : Torus p.2 := by
    obtain ⟨q,hq,rfl⟩ := hp
    exact fun i => mul_ne_zero (expo_torus b i) (mon_torus D (hc.1 q hq) i)
  refine ⟨ht,?_⟩
  intro p hp h
  have hs : pairMap S p ∈ W := by
    apply hc.2 _ (mon_torus S hp)
    intro f hf hz
    apply regular_agreement ht hp h (clear_pair S hf)
      (F := fun q => f (coords (pairMap S q))) (G := fun _ => 0)
      (show RegularFn (fun _ : Point n => (0 : ℂ)) from
        ⟨_,_,Poly.c 0,Poly.c 1,fun _ _ => ⟨one_ne_zero,mul_one _⟩⟩)
    rintro _ ⟨q,hq,rfl⟩
    rw [pair_restore S D b hSD hb q (hc.1 q hq)]
    exact hz q hq
  refine ⟨_,hs,?_⟩
  rw [← restore_after_pair _ _ _ p hp]
  have H (i : Coord n) : coords (restore (D*S) b p) i = coords p i := by
    apply regular_agreement ht hp h (clear_restore (D*S) b (Poly.x i))
      (show RegularFn (fun t : Point n => coords t i) from
        ⟨_,_,Poly.x i,Poly.c 1,fun _ _ => ⟨one_ne_zero,mul_one _⟩⟩)
    rintro _ ⟨q,hq,rfl⟩
    rw [restore_after_pair _ _ _ _ (ht _ ⟨q,hq,rfl⟩),
      pair_restore S D b hSD hb q (hc.1 q hq)]
  exact Prod.ext (funext fun i => H (.inl i)) (funext fun i => H (.inr i))


theorem imageClosure_restore {W : Set (Point r)} (hc : ClosedG W)
    (S : Rows r n) (D : Rows n r) (b : Vec n)
    (hSD : S*D = 1) (hb : addMap S b = 0) :
    imageClosure (restore D b '' W) S = W := by
  ext p
  constructor
  · intro hp
    apply hc.2 _ hp.1
    intro f hf hz
    apply hp.2 f hf
    rintro _ ⟨q,hq,rfl⟩
    rw [pair_restore S D b hSD hb q (hc.1 q hq)]
    exact hz q hq
  intro hp
  rw [← pair_restore S D b hSD hb p (hc.1 p hp)]
  exact map_into (closed_restore_image hc S D b hSD hb) S ⟨p,hp,rfl⟩

theorem split_restore {W : Set (Point r)} (ht : ∀ q ∈ W, Torus q.2)
    (S : Rows r n) (D : Rows n r) (b : Vec n)
    (hSD : S*D = 1) (hb : addMap S b = 0) {o : Point r} (ho : o ∈ W)
    (ha : ∀ (a : Row r), a ≠ 0 → ∀ c : ℂ, ∃ p ∈ W, lin a p.1 ≠ c) :
    Split (restore D b '' W) (restore D b o) S D := by
  have proj (p : Point r) (hp : p ∈ W) : addMap S (restore D b p).1 = p.1 :=
    congrArg Prod.fst (pair_restore S D b hSD hb p (ht p hp))
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    rw [map_sub_vec,proj p hp,proj o ho,map_sub_vec]
    change _ = (b + addMap D p.1) - (b + addMap D o.1)
    abel
  intro a h
  by_contra hn
  obtain ⟨p,hp,hp'⟩ := ha a hn (lin a o.1)
  apply hp'
  have e := h _ ⟨p,hp,rfl⟩
  rw [map_sub_vec,proj p hp,proj o ho] at e
  apply sub_eq_zero.mp
  simpa [lin,mul_sub,Finset.sum_sub_distrib] using e

/-- The number of quotient coordinates is intrinsic. In particular the constructed
    surviving factor has the precise width used by Component, not an upper bound. -/
theorem Split.rowCount_le {U : Set (Point n)} {o : Point n}
    {S : Rows r n} {D : Rows n r} {T : Rows k n} {E : Rows n k}
    (h : Split U o S D) (h' : Split U o T E) : r ≤ k := by
  have ident : (S*E)*(T*D) = 1 := by
    apply sub_eq_zero.mp
    apply h.vanish
    intro p hp
    have e (B C : Rows r r) (x : Vec r) : addMap (B-C) x = addMap B x - addMap C x := by
      funext i
      simp [addMap,lin,sub_mul,Finset.sum_sub_distrib]
    rw [e,add_comp,add_comp,add_comp,h.back p hp,h'.back p hp,EAC.add_one,sub_self]
  have inj : Function.Injective (T*D).mulVecLin := by
    intro x y he
    have hxy := congrArg (S*E).mulVecLin he
    change ((S*E).mulVecLin.comp (T*D).mulVecLin) x =
      ((S*E).mulVecLin.comp (T*D).mulVecLin) y at hxy
    rwa [← Matrix.mulVecLin_mul,ident,Matrix.mulVecLin_one] at hxy
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective (f := (T*D).mulVecLin) inj

theorem Split.width_eq {U : Set (Point n)} {o : Point n} {S : Rows r n} {D : Rows n r}
    (h : Split U o S D) : width U o = r := by
  obtain ⟨S',D',h'⟩ := split U o
  exact Nat.le_antisymm (h'.rowCount_le h) (h.rowCount_le h')


/-- Integer split coordinates preserve all joint dimension thresholds, in both
    directions; neither generic finiteness nor an unproved dimension theorem is used. -/
theorem Split.coord_rank_iff {U : Set (Point n)} {o : Point n} {d : ℕ}
    {S : Rows r n} {D : Rows n r} (h : Split U o S D) (hc : ClosedG U)
    (hi : Irred U) (hf : Frozen U o) :
    AtLeast U coords d ↔ AtLeast (imageClosure U S) coords d := by
  refine ⟨?_,project_upper hc hi⟩
  intro hl'
  apply with_generic hi
  intro K _ _ _ q hq
  have hl := rank_low (F := coords) hc hq
    (fun i => ⟨_,_,Poly.x i,Poly.c 1,fun p _ => ⟨one_ne_zero,mul_one _⟩⟩) hl'
  obtain ⟨s,hs⟩ := rank_high (F := block S) (d := d) hq
    (hl.trans (((geom K).cRk_mono (h.coord_span hc hf hq)).trans ((geom K).cRk_closure _).le))
  exact ⟨s,fun f hg hz => hs _ hg fun p hp => hz _ (map_into hc S hp)⟩

/-- The additive projection dimension is likewise preserved at every threshold. -/
theorem Split.add_rank_iff {U : Set (Point n)} {o : Point n} {d : ℕ}
    {S : Rows r n} {D : Rows n r} (h : Split U o S D) (hc : ClosedG U)
    (hi : Irred U) (hf : Frozen U o) :
    AtLeast U Prod.fst d ↔ AtLeast (imageClosure U S) Prod.fst d := by
  apply with_generic hi
  intro K _ _ _ q hq
  refine ⟨?_,fun hu => rank_high hq ((projected_low hc hq hu).trans
    (((geom K).cRk_mono (additive_span q S)).trans ((geom K).cRk_closure _).le))⟩
  intro hd
  have hl := rank_low (F := Prod.fst) hc hq
    (fun i => ⟨_,_,Poly.x (.inl i),Poly.c 1,fun p _ => ⟨one_ne_zero,mul_one _⟩⟩) hd
  let L := Algebra.adjoin ℂ (axSet q S)
  have incl : ran q Prod.fst ⊆ (geom K).closure (axSet q S) := by
    rintro _ ⟨i,rfl⟩
    rw [geom,AlgebraicIndependent.matroid_closure_eq]
    let b := offset S D o
    have e : q (fun p => p.1 i) = algebraMap ℂ K (b i) +
        ∑ j, algebraMap ℂ K (D i j) * q (fun p => addMap S p.1 j) := by
      simp_rw [← q.commutes,← map_mul,← map_sum,← map_add]
      apply q_zero hq
      intro p hp
      simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply]
      exact (congrFun (congrArg Prod.fst (h.inverse hc hf p hp)) i).symm
    have hm : q (fun p => p.1 i) ∈ L := by
      rw [e]
      refine L.add_mem (L.algebraMap_mem _) (L.sum_mem fun j _ => ?_)
      exact L.mul_mem (L.algebraMap_mem _) (Algebra.subset_adjoin ⟨j,rfl⟩)
    exact (Subalgebra.algebraicClosure L K).algebraMap_mem (⟨_,hm⟩ : L)
  obtain ⟨s,hs⟩ := rank_high (F := fun p => addMap S p.1) (d := d) hq
    (hl.trans (((geom K).cRk_mono incl).trans ((geom K).cRk_closure _).le))
  exact ⟨s,fun f hg hz => hs _ hg fun p hp => hz _ (map_into hc S hp)⟩

/-- Inverse reconstruction from the surviving quotient factor in the written
    specialization proof (lines 675–692); the conclusion is the original Open12.Component,
    not an intermediate or a weakened surrogate. The rank-one branch does not require
    character freeness. The hypotheses do not include any chart or exponential points. -/
theorem component_of_surviving {W : Set (Point r)} {V : Set (Point n)}
    {g : (Coord r → ℂ) → ℂ} {f : (Coord n → ℂ) → ℂ}
    (S : Rows r n) (D : Rows n r) (b : Vec n) (hSD : S*D = 1) (hb : addMap S b = 0)
    (A : Rows k n) (u : Vec k) (hc : ClosedG V)
    (hcW : ClosedG W) (hi : Irred W) (hd : AddDim W 1) (hw : Fold W)
    (ha : ∀ (a : Row r), a ≠ 0 → ∀ c : ℂ, ∃ p ∈ W, lin a p.1 ≠ c)
    (hm : 2 ≤ r → ∀ (a : Row r), a ≠ 0 → ∀ c : ℂ, ∃ p ∈ W, chi a p.2 ≠ c)
    (hg : Principal W (fun p => restore D b p ∈ above V A (graph u) ∧
      f (coords (restore D b p)) ≠ 0) g) : Component V A f u := by
  obtain ⟨o,ho⟩ := hi.1
  let U := restore D b '' W
  have hcl : ClosedG U := closed_restore_image hcW S D b hSD hb
  have hir : Irred U := restore_image_irred D b hi hcW.1
  have hfr : Frozen U (restore D b o) := frozen_restore_image D b hcW.1 ha
  have hsplit : Split U (restore D b o) S D := split_restore hcW.1 S D b hSD hb ho ha
  have hW : imageClosure U S = W := imageClosure_restore hcW S D b hSD hb
  have coord (d : ℕ) : AtLeast U coords d ↔ AtLeast W coords d := by
    rw [← hW]
    exact hsplit.coord_rank_iff hcl hir hfr
  have add (d : ℕ) : AtLeast U Prod.fst d ↔ AtLeast W Prod.fst d := by
    rw [← hW]
    exact hsplit.add_rank_iff hcl hir hfr
  obtain ⟨hsub,hne⟩ := restore_from_principal D b A u hi hcW.1 hc hg
  refine ⟨U,restore D b o,⟨o,ho,rfl⟩,hsub,hcl,hir,
    ⟨(add 1).mpr hd.1,fun h => hd.2 ((add _).mp h)⟩,?_,?_,hfr,?_,hne⟩
  · rw [hsplit.width_eq]
    exact (coord r).mpr hw.1
  · rw [hsplit.width_eq]
    exact fun h => hw.2 ((coord _).mp h)
  rw [hsplit.width_eq]
  exact fun hr => noExtra_restore_image D b hcW.1 (hm hr)


/-- Split quotient data produced by the slab-test/specialized-factor step. The
    only addition to Factor's quotient description is retention of the integral
    retraction and its normalized translation. -/
def SplitSurvivor (V : Set (Point n)) (A : Rows k n) (f : (Coord n → ℂ) → ℂ)
    (u : Vec k) : Prop :=
  ∃ r, 0 < r ∧ r ≤ n-k ∧ ∃ W : Set (Point r),
    ClosedG W ∧ Irred W ∧ Fold W ∧ AddDim W 1 ∧ (2 ≤ r → Free W) ∧
    ∃ (S : Rows r n) (D : Rows n r) (b : Vec n), S*D = 1 ∧ addMap S b = 0 ∧
    ∃ g, Principal W (fun p => restore D b p ∈ above V A (graph u) ∧
      f (coords (restore D b p)) ≠ 0) g

theorem Split.normalized {U : Set (Point n)} {o : Point n} {S : Rows r n} {D : Rows n r}
    (h : Split U o S D) : addMap S (offset S D o) = 0 := by
  rw [offset,← add_comp,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
    h.identity,Matrix.one_mul,sub_self]
  funext i
  simp [addMap,lin]

/-- Exact pointwise equivalence. In particular the open set and the quantifier
    over all base graph points may be kept exactly as in Frontier12. -/
theorem component_iff_splitSurvivor {V : Set (Point n)} {A : Rows k n}
    {f : (Coord n → ℂ) → ℂ} {u : Vec k}
    (hcV : ClosedG V) (hsA : Sat A) (hf : Poly f) :
    Component V A f u ↔ SplitSurvivor V A f u := by
  constructor
  · rintro ⟨U,o,ho,hsub,hc,hi,ha,hl,hu,hfr,hn,hne⟩
    obtain ⟨S,D,h⟩ := split U o
    have he : A*D = 0 := h.kernel ho (u := u)
      (fun p hp => congrArg Prod.fst (hsub hp).2)
    exact ⟨width U o,h.pos ha,h.dim_le hsA he,imageClosure U S,image_closed U S,
      image_irred hc hi S,h.fold hc hi hfr hl hu,h.additive hc hi hfr ha,
      fun hr => h.free ho hc (hn hr),S,D,offset S D o,h.identity,h.normalized,
      h.principal_open hc hfr hsub hf hne⟩
  rintro ⟨r,hr,_,W,hc,hi,hw,hd,hfree,S,D,b,hSD,hb,g,hg⟩
  apply component_of_surviving S D b hSD hb A u hcV hc hi hd hw ?_
    (fun h a ha c => (hfree h a ha c).2) hg
  by_cases h : 2 ≤ r
  · exact fun a ha c => (hfree h a ha c).1
  obtain rfl : r = 1 := by omega
  exact add_moves hd


/-- With the identical order of quantifiers as RelativeComponents, and no global
    chart assumption, it suffices to construct the split specialized survivor. -/
def RelativeSurvivors : Prop :=
  ∀ (n k : ℕ) (V : Set (Point n)) (A : Rows k n) (R : Point n → Prop) f,
    Surface V → Low V → Maximal V A → Request V R → Principal V R f →
    Hyp (imageClosure V A) → Fold (imageClosure V A) → AddDim (imageClosure V A) 1 →
    AtLeast V (EAC.joint A) (k+1) → ¬AtLeast V (EAC.joint A) (k+2) →
    ∃ g, Principal (imageClosure V A)
      (fun p => ∀ u, p = graph u → SplitSurvivor V A f u) g

theorem relativeComponents_iff : RelativeComponents ↔ RelativeSurvivors := by
  constructor
  · intro h n k V A R f hv low hm req hf hbase hfold hdim lo hi
    obtain ⟨g,hg,hne,good⟩ := h n k V A R f hv low hm req hf hbase hfold hdim lo hi
    exact ⟨g,hg,hne,fun p hp hgp u hu =>
      (component_iff_splitSurvivor hv.1.1 hm.1.2.2.2.1 hf.1).mp (good p hp hgp u hu)⟩
  intro h n k V A R f hv low hm req hf hbase hfold hdim lo hi
  obtain ⟨g,hg,hne,good⟩ := h n k V A R f hv low hm req hf hbase hfold hdim lo hi
  exact ⟨g,hg,hne,fun p hp hgp u hu =>
    (component_iff_splitSurvivor hv.1.1 hm.1.2.2.2.1 hf.1).mpr (good p hp hgp u hu)⟩


end EAC.ResultI.Count.HP.Path.Relative
end
