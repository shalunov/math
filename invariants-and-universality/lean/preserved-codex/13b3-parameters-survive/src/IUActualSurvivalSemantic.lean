import IUActualSurvivalFromClass

/-!
# Preservation independent of the presentation of the ordinal class

The same forcing argument also works without the finite class definition
in the membership sentence. This version only projects the actual blocks
and the elementary cuts. In particular it accepts the exact semantic
witness of the previously checked rank-initial predicate, with its original
diagram, fixed level and representative set.
-/
noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}


variable (P : InternalForcing M) {G : Set P.Conditions} (hg : Generic P G)
  (U : Ground M θ) (h : AllSharp M θ)
include hg U h

theorem AllSharp.extension_covered : Ambient.Covered (extension P G) θ := by
  intro x y hx hy
  obtain ⟨τ,hτ,nt,rfl⟩ := (mem_extension P G x).mp hx
  obtain ⟨σ,hσ,ns,rfl⟩ := (mem_extension P G y).mp hy
  obtain ⟨p⟩ := local_seed P U h hτ hσ
  have tr := observed.transitive p.B θ
  obtain ⟨cp,co,u,_,_,v⟩ := packed_parameters P tr p.fixed
  have sub := p.stages.subset (groundTransitive P) U.height
  let W := genericWorld observed p.B U.height.lim U.height.infinite p.good.cuts
    (restrict P tr cp co) (restrict_generic P tr cp co sub hg) u
  have read := restrict_mem_iff P tr cp co G
  exact ⟨W,restrict_extension P tr cp co G sub,
    (read _).mpr ⟨_,u,nt,rfl⟩,(read _).mpr ⟨_,v,ns,rfl⟩,rfl,rfl⟩

/-- Only the joined ordinal parameter is transferred in this argument.
Its relative universe reconstructs the actual arbitrary parameter. -/
theorem AllSharp.extension_seed (hx : x ∈ extension P G) :
    Nonempty (Seed (extension P G) θ x) := by
  let o := U.height
  obtain ⟨τ,ht,_,rfl⟩ := (mem_extension P G x).mp hx
  obtain ⟨q⟩ := h.seed P.carrier_mem
  obtain ⟨d,hd,e,f,ls⟩ := ground_lists P o q.good q.small q.sub q.fixed
  have he := q.stages.subset (groundTransitive P) o f
  obtain ⟨p⟩ := h.seed (parameters_mem P U.base ht ((U.ord _).mpr o.infinite)
    ((U.ord _).mpr hd) he)
  have tr := observed.transitive p.B θ
  have sub := p.stages.subset (groundTransitive P) o
  obtain ⟨cp,co,t,_,_,r⟩ := packed_parameters P tr p.fixed
  let F := restrict P tr cp co
  have gf := restrict_generic P tr cp co sub hg
  let Q := joinCode p.B p.δ d (indices P G d e)
  have g : Q ∈ extension F G := code_mem P G o p.good hg sub p.small hd p.sub cp co r
  obtain ⟨σ,u,n,k⟩ := (mem_extension F G _).mp g
  have b := o.add _ p.small _ hd
  obtain ⟨a,ha,_,z⟩ := preserved_points o.lim o.infinite p.good F gf u n _ b
  rw [←k] at z
  have y := (recover_value P G o z p.small hd p.sub p.fixed ls rfl).2
  let W := genericWorld observed p.B o.lim o.infinite p.good.cuts F gf t
  have up := restrict_extension P tr cp co G sub
  exact ⟨⟨Q,_,_,up g,b,join_bound p.sub,y,fun _ hi => up (W.boundedFor ⟨_,g⟩ hi).2.1,
    z,(p.blocks.after ha).mono (all_old P hg U h)⟩⟩

theorem AllSharp.extension_all : AllSharp (extension P G) θ := by
  intro x hx
  obtain ⟨p⟩ := h.extension_seed P hg U hx
  obtain ⟨s,t,_⟩ := p.complete U.height (h.extension_covered P hg U) hx
  exact ⟨s,⟨t⟩⟩

omit hg U h

theorem semantic_preservation (Z : GroundBase M) (ground : AllSharp M (ordinals M).rank)
    (gen : Generic P G) : AllSharp (extension P G) (ordinals M).rank := by
  obtain ⟨_,⟨p⟩⟩ := ground _ P.carrier_mem
  exact ground.extension_all P gen ⟨Z,p.height,ordinals_iff (groundTransitive P)⟩

open Inside
open scoped Cardinal

variable {κ : Cardinal.{u}}

theorem of_goodClass (t : Silver.GoodClass κ C B) : Points κ.ord B C := by
  refine ⟨fun z hz => ?_,t.2⟩
  obtain ⟨h,ord⟩ := t.1 _ hz
  exact ⟨_,ZFSet.mem_vonNeumann.mp h,ord.toZFSet_rank_eq.symm⟩

theorem blocks_of_goodClass (hk : κ.IsInaccessible) (t : Silver.GoodClass κ C B) :
    Blocks (V κ) κ.ord C := by
  intro a ha d hd
  obtain ⟨f,g,m,e,p⟩ := Silver.segments hk t a d ha hd
  let j := @Ordinal.ToType.mk d
  let b (i : Set.Iio d) := f (j i)
  have card : #d.ToType < κ := by rw [Cardinal.mk_toType]; exact Cardinal.lt_ord.mp hd
  have lt (i) := Silver.class_lt t.1 (p i).2.1
  have sup : (⨆ i, f i) < κ.ord :=
    Ordinal.iSup_lt_of_lt_cof (card.trans_le hk.le_cof_ord) lt
  have eq : blockGraph b = g.val := by
    rw [e,blockGraph]
    exact congrArg ordGraph (funext fun i => congrArg Ordinal.toZFSet
      (congrArg f (j.apply_symm_apply i)))
  refine ⟨b,fun _ _ h => m (j.strictMono h),eq.symm ▸ g.prop,?_,_,
    (Cardinal.isSuccLimit_ord hk.aleph0_lt.le).succ_lt sup,fun i => ?_⟩
  · exact range_mem hk card _ (fun i => (t.1 _ (p (j i.toOrd)).2.1).1)
  · exact ⟨(p (j i)).1,Order.lt_succ_iff.mpr (Ordinal.le_iSup f (j i)),(p (j i)).2.1⟩

/-- Literal import of any passing rank-initial witness, without invoking
the result constructing such witnesses. This is a one-way semantic map. -/
theorem of_silver_sharp (hk : κ.IsInaccessible) {v w : Silver.Cell κ}
    (t : Silver.SharpMeaning hk v w) : Sharp (V κ) κ.ord v.val w.val := by
  obtain ⟨data,c,b,R,Q,d,_,_,_,T,_,s,r,m,k,l,z⟩ := t
  have q := of_goodClass l.1
  have hc := q.lt r.1
  have x : v.val ∈ levels Q.val c := (observed.transitive _ _).mem_trans
    (show v.val ∈ T.val by rw [m.2.2.1]; exact Presentation.root_mem _) k.2.2.1
  have dc : d.val.rank < c := by
    have h := ZFSet.rank_lt_of_mem k.1
    rwa [observed.rank_eq] at h
  have sub : Q.val ⊆ d.val.rank.toZFSet := by rw [m.1.toZFSet_rank_eq]; exact m.2.1
  let p : Seed (V κ) κ.ord v.val :=
    ⟨_,_,_,Q.prop,dc.trans hc,sub,observed.monotone Q.val hc.le x,
      fun _ h => Silver.small hk _ h,q,blocks_of_goodClass hk l.1⟩
  exact ⟨⟨p,c,b,R.val,dc,x,r,R.prop,of_goodClass z.1,fun _ h => Silver.small hk _ h,
    l.2 ▸ s.prop,w.prop,z.2⟩⟩

theorem of_silver_sentence (hk : κ.IsInaccessible)
    (t : @Sentence.Realize Silver.membership (V κ) (Silver.memberStructure (V κ))
      (Silver.everySetHasASharp hk)) : AllSharp (V κ) κ.ord := by
  intro x hx
  obtain ⟨w,h⟩ := (Silver.sentence_iff hk).mp t ⟨_,hx⟩
  exact ⟨w.val,of_silver_sharp hk h⟩

/-- Optional input bridge at an inaccessible rank. The general
preservation argument does not depend on this specialization. -/
theorem silver_ground (hk : κ.IsInaccessible)
    (t : @Sentence.Realize Silver.membership (V κ) (Silver.memberStructure (V κ))
      (Silver.everySetHasASharp hk)) (F : InternalForcing (V κ))
    {H : Set F.Conditions} (g : Generic F H) : AllSharp (extension F H) κ.ord := by
  have h := of_silver_sentence hk t
  obtain ⟨_,⟨p⟩⟩ := h _ F.carrier_mem
  have base : GroundBase (V κ) := by
    have lim := Cardinal.isSuccLimit_ord hk.aleph0_lt.le
    constructor
    · intro x y hx hy
      rw [ZFSet.mem_vonNeumann,ZFSet.rank_pair]
      exact max_lt (lim.succ_lt (ZFSet.mem_vonNeumann.mp hx))
        (lim.succ_lt (ZFSet.mem_vonNeumann.mp hy))
    · intro x hx
      exact ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_sUnion_le x).trans_lt (ZFSet.mem_vonNeumann.mp hx))
    · exact fun _ _ => prod_mem hk
  exact h.extension_all F g ⟨base,p.height,fun i => by
    rw [ZFSet.mem_vonNeumann,Ordinal.rank_toZFSet]⟩

end IU.CardinalFoundation.Survival
