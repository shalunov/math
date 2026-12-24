import IUCompactFibreDerivativeTransfinite
import IUPrimeChainWadgeOuter493

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

/-- Clopen output cell, and finite source information on each side. -/
structure FibreSplitChart where
  output : CubeCellName
  positive : List ℕ
  negative : List ℕ

instance : Countable FibreSplitChart :=
  (show Injective (fun z : FibreSplitChart=>(z.output,z.positive,z.negative)) from by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl).countable

variable {X : Type*}

def FibreSplitChart.pos (c : FibreSplitChart) (f : BaireTape→X×Cantor) : Set BaireTape :=
  bairePrefixCell c.positive ∩ (Prod.snd∘f) ⁻¹' cubeCell c.output

def FibreSplitChart.neg (c : FibreSplitChart) (g : BaireTape→X×Cantor) : Set BaireTape :=
  bairePrefixCell c.negative ∩ (Prod.snd∘g) ⁻¹' cubeCell c.output

def FibreSplitChart.hits (c : FibreSplitChart) (f g : BaireTape→X×Cantor)
    (Z : Set BaireTape) (x : X) : Prop :=
  ∃ q∈c.neg g,(g q).1=x ∧
    (g q).2∈closure (fibreSection (f '' (Z∩c.pos f)) x)

theorem FibreSplitChart.hits_mono (c : FibreSplitChart) {f g : BaireTape→X×Cantor}
    {Z Z' : Set BaireTape} (sub : Z⊆Z') {x : X} :
    c.hits f g Z x → c.hits f g Z' x := by
  rintro ⟨q,hq,e,h⟩
  exact ⟨q,hq,e,closure_mono (preimage_mono (image_mono (inter_subset_inter sub Subset.rfl))) h⟩

def FibreSplitChart.splits (c l r : FibreSplitChart) (k : ℕ) : Prop :=
  cubeCell l.output⊆cubeCell c.output ∧ cubeCell r.output⊆cubeCell c.output ∧
  Disjoint (cubeCell l.output) (cubeCell r.output) ∧
  bairePrefixCell l.positive⊆bairePrefixCell c.positive ∧
  bairePrefixCell r.positive⊆bairePrefixCell c.positive ∧
  bairePrefixCell l.negative⊆bairePrefixCell c.negative ∧
  k≤l.output.1 ∧ k≤r.output.1 ∧ k≤r.positive.length ∧ k≤l.negative.length

theorem bairePrefixCell_mono_length (b : BaireTape) {n m : ℕ} (h : n≤m) :
    bairePrefixCell (naturalPath b m)⊆bairePrefixCell (naturalPath b n) := by
  rw [bairePrefixCell_at_path,bairePrefixCell_at_path]
  exact PiNat.cylinder_anti b h

theorem cubeCell_read_mono (b : Cantor) {n m : ℕ} (h : n≤m) :
    cubeCell ⟨m,wordRead m b⟩⊆cubeCell ⟨n,wordRead n b⟩ := by
  intro y hy
  change wordRead m y=wordRead m b at hy
  change wordRead n y=wordRead n b
  funext i
  exact congrFun hy ⟨i.val,i.isLt.trans_le h⟩

/-- The literal pair of replacement packets in one successor stage.
The right negative witness has deliberately been reset. -/
theorem fibreSplitChart_at_successor [TopologicalSpace X]
    {f g : BaireTape→X×Cantor} (cf : Continuous f)
    (dis : Disjoint (range f) (range g)) {V : ℕ→Set BaireTape}
    (basis : IsTopologicalBasis (range V)) {Z : Set BaireTape}
    (c : FibreSplitChart) (k : ℕ) {x : X}
    (h : c.hits f g (fibreDerivative f (range g) V Z) x) :
    ∃ l r : FibreSplitChart,c.splits l r k ∧ l.hits f g Z x ∧ r.hits f g Z x := by
  obtain ⟨q,hq,eqQ,hqCl⟩ := h
  obtain ⟨y,_,hy⟩ := mem_closure_iff.mp hqCl univ isOpen_univ (mem_univ _)
  obtain ⟨p,hp,eqP⟩ := hy
  have ex : (f p).1=x := congrArg Prod.fst eqP
  have ey : (f p).2=y := congrArg Prod.snd eqP
  have diff : (g q).2≠(f p).2 := by
    intro he
    have ee : f p=g q := Prod.ext (ex.trans eqQ.symm) he.symm
    exact Set.disjoint_left.mp dis (mem_range_self p) (ee ▸ mem_range_self q)
  obtain ⟨i,hi⟩ : ∃ i,(g q).2 i≠(f p).2 i := by
    by_contra! h
    exact diff (funext h)
  let m := max k (max c.output.1 (i+1))
  have kt : k≤m := le_max_left _ _
  have mc : c.output.1≤m := (le_max_left _ _).trans (le_max_right _ _)
  have mi : i<m := (Nat.lt_succ_self i).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  let d0 : CubeCellName := ⟨m,wordRead m (g q).2⟩
  let d1 : CubeCellName := ⟨m,wordRead m (f p).2⟩
  have sub0 : cubeCell d0⊆cubeCell c.output := by
    have he : wordRead c.output.1 (g q).2=c.output.2 := hq.2
    simpa only [d0,he] using cubeCell_read_mono (g q).2 mc
  have sub1 : cubeCell d1⊆cubeCell c.output := by
    have he : wordRead c.output.1 (f p).2=c.output.2 := hp.2.2
    simpa only [d1,he] using cubeCell_read_mono (f p).2 mc
  have dr : Disjoint (cubeCell d0) (cubeCell d1) := by
    rw [Set.disjoint_left]
    intro z h0 h1
    change wordRead m z=wordRead m (g q).2 at h0
    change wordRead m z=wordRead m (f p).2 at h1
    exact hi (congrFun (h0.symm.trans h1) ⟨i,mi⟩)
  let pLen := max k c.positive.length
  let qLen := max k c.negative.length
  let l : FibreSplitChart := ⟨d0,c.positive,naturalPath q qLen⟩
  let r : FibreSplitChart := ⟨d1,naturalPath p pLen,[]⟩
  have subP : bairePrefixCell r.positive⊆bairePrefixCell c.positive := by
    have he : naturalPath p c.positive.length=c.positive := hp.2.1
    simpa only [r,he] using bairePrefixCell_mono_length p (le_max_right k c.positive.length)
  have subQ : bairePrefixCell l.negative⊆bairePrefixCell c.negative := by
    have he : naturalPath q c.negative.length=c.negative := hq.1
    simpa only [l,he] using bairePrefixCell_mono_length q (le_max_right k c.negative.length)
  have inv : c.splits l r k := by
    refine ⟨sub0,sub1,dr,Subset.rfl,subP,subQ,kt,kt,?_,?_⟩
    · simpa only [r,naturalPath_length] using le_max_left k c.positive.length
    · simpa only [l,naturalPath_length] using le_max_left k c.negative.length
  refine ⟨l,r,inv,?_,?_⟩
  · refine ⟨q,⟨?_,rfl⟩,eqQ,?_⟩
    · rw [show l.negative=naturalPath q qLen from rfl,bairePrefixCell_at_path]
      exact PiNat.mem_cylinder_iff_eq.mpr rfl
    · apply mem_closure_iff.mpr
      intro O oO hO
      obtain ⟨v,hv,hvS⟩ := mem_closure_iff.mp hqCl (O∩cubeCell d0)
        (oO.inter (cubeCell_open d0)) ⟨hO,rfl⟩
      obtain ⟨t,ht,et⟩ := hvS
      have eq : (f t).2=v := congrArg Prod.snd et
      refine ⟨v,hv.1,⟨t,⟨ht.1.1,ht.2.1,?_⟩,et⟩⟩
      change (f t).2∈cubeCell d0
      rw [eq]
      exact hv.2
  · have openR : IsOpen (r.pos f) :=
      (bairePrefixCell_clopen r.positive).2.inter
        ((cubeCell_open d1).preimage (continuous_snd.comp cf))
    have hpR : p∈r.pos f := by
      refine ⟨?_,rfl⟩
      rw [show r.positive=naturalPath p pLen from rfl,bairePrefixCell_at_path]
      exact PiNat.mem_cylinder_iff_eq.mpr rfl
    obtain ⟨_,⟨n,rfl⟩,hn,sub⟩ := basis.exists_subset_of_mem_open hpR openR
    have hbad : p∈badFibreOn f (range g) Z (V n) := by
      rcases mem_iInter.mp hp.1.2 n with hn'|ok
      · exact (hn' hn).elim
      · exact ok
    obtain ⟨⟨x',y'⟩,⟨cl,⟨q',eq⟩⟩,ex'⟩ := hbad
    change x'=(f p).1 at ex'
    subst x'
    rw [ex] at eq cl
    have smallCl : fibreSection (f '' (Z∩V n)) x⊆cubeCell d1 := by
      rintro z ⟨t,ht,et⟩
      have h : (f t).2∈cubeCell d1 := (sub ht.2).2
      have e : (f t).2=z := congrArg Prod.snd et
      rwa [e] at h
    have out : y'∈cubeCell d1 := (closure_minimal smallCl (cubeCell_closed d1)) cl
    have negQ : q'∈bairePrefixCell r.negative := rfl
    have yEq : (g q').2=y' := congrArg Prod.snd eq
    have xEq : (g q').1=x := congrArg Prod.fst eq
    refine ⟨q',⟨negQ,?_⟩,xEq,?_⟩
    · change (g q').2∈cubeCell d1
      rwa [yEq]
    · rw [yEq]
      exact closure_mono (preimage_mono (image_mono (inter_subset_inter Subset.rfl sub))) cl

theorem FibreSplitChart.staged_hits_antitone {f g : BaireTape→X×Cantor}
    {V : ℕ→Set BaireTape} (c : FibreSplitChart) (x : X) :
    Antitone (fun a : CountableRank=>c.hits f g (fibreDerivativeStage f (range g) V a.val) x) := by
  intro a b le hb
  exact c.hits_mono (fibreDerivativeStage_antitone f (range g) V (show a.val≤b.val from le)) hb

/-- The finite stage extends at every countable rank with the *same*
pair of child charts. Countability is of the chart codes, not of the
base points or of all ordinals that were tested. -/
theorem fibreSplitChart_split_preserving_all_ranks [TopologicalSpace X]
    {f g : BaireTape→X×Cantor} (cf : Continuous f)
    (dis : Disjoint (range f) (range g)) {V : ℕ→Set BaireTape}
    (basis : IsTopologicalBasis (range V)) (L : List FibreSplitChart)
    (c : FibreSplitChart) (hc : c∈L) (k : ℕ)
    (compatible : ∀ a : CountableRank,∃ x : X,∀ d∈L,
      d.hits f g (fibreDerivativeStage f (range g) V a.val) x) :
    ∃ l r : FibreSplitChart,c.splits l r k ∧
      ∀ a : CountableRank,∃ x : X,∀ d∈l::r::L,
        d.hits f g (fibreDerivativeStage f (range g) V a.val) x := by
  by_contra! failure
  let U := {v : FibreSplitChart×FibreSplitChart // c.splits v.1 v.2 k}
  have bounds (v : U) : ∃ a : CountableRank,∀ x : X,∃ d∈v.val.1::v.val.2::L,
      ¬d.hits f g (fibreDerivativeStage f (range g) V a.val) x :=
    failure v.val.1 v.val.2 v.property
  choose b notgood using bounds
  let a : CountableRank := ⟨⨆ v : U,(b v).val,Ordinal.iSup_lt_omega_one (fun v=>(b v).property)⟩
  obtain ⟨x,hx⟩ := compatible (nextCountableRank a)
  have h0 := hx c hc
  change c.hits f g (fibreDerivativeStage f (range g) V (Order.succ a.val)) x at h0
  rw [succ_eq_add_one,fibreDerivativeStage_add_one] at h0
  obtain ⟨l,r,split,hl,hr⟩ := fibreSplitChart_at_successor cf dis basis c k h0
  let v : U := ⟨(l,r),split⟩
  obtain ⟨d,hd,fail⟩ := notgood v x
  apply fail
  have ha : b v≤a := Ordinal.le_iSup (fun v=>(b v).val) v
  apply d.staged_hits_antitone x ha
  change d∈l::r::L at hd
  simp only [List.mem_cons] at hd
  rcases hd with rfl|rfl|hd
  · exact hl
  · exact hr
  · exact d.staged_hits_antitone x (show a.val≤Order.succ a.val from Order.le_succ _) (hx d hd)

end InvariantsUniversality.CountableNovikov
