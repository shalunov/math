import CohenSubordinalCollapse16410

/-! Actual ordinal well-orderability of every set of the concrete
same-filter Cohen carrier. Use the checked valuation graph, a ground
ordinal enumeration of names, least labels, and the no-Choice internal
collapse of a suborder of an ordinal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace IU16410.CohenRealization
open IU11121.Forcing
variable {V : ZFCModel.{0}} {F : GenericFilter V}
variable {M : Sets.{0}}

private theorem map_fields (law : ValOperations M) {A B f x y : M.obj} (hm : M.Map f A B)
    (p : M.atPair f x y) : M.mem x A ∧ M.mem y B ∧ M.app f x = y := by
  obtain ⟨u,hu,e⟩ := hm.1 _ p
  obtain ⟨rfl,ey⟩ := law.ordered_injective e
  exact ⟨hu,ey.symm ▸ (hm.2 x hu).1,ey.symm⟩

private def Composed (M : Sets.{0}) : Weak.Relation M :=
  fun s x z => ∃ y, M.atPair (s 0) x y ∧ M.atPair (s 1) y z

private theorem dComposed (law : ValOperations M) : Weak.Coded M (Composed M) := by
  intro ι x z
  unfold Composed
  apply Weak.D.some
  exact (Weak.D.atPair law (ι 0+1) (x+1) 0).both (Weak.D.atPair law (ι 1+1) 0 (z+1))

private theorem weak_equinum_trans (law : Weak.Fragment M) {A B C : M.obj}
    (ab : M.Equinum A B) (bc : M.Equinum B C) : M.Equinum A C := by
  obtain ⟨f,hf,fi,fo⟩ := ab
  obtain ⟨g,hg,gi,go⟩ := bc
  let s := push f (Weak.env g)
  have total (x) (hx : M.mem x A) : ∃! z, Composed M s x z := by
    have yb := (hf.2 _ hx).1
    refine ⟨M.app g (M.app f x),⟨_,(hf.2 x hx).2,(hg.2 _ yb).2⟩,?_⟩
    rintro z ⟨y,xy,yz⟩
    exact (map_fields law.toValOperations hg yz).2.2.symm.trans
      (congrArg (M.app g) (map_fields law.toValOperations hf xy).2.2.symm)
  have bound (x z) (_ : M.mem x A) (h : Composed M s x z) : M.mem z C := by
    obtain ⟨y,_,p⟩ := h
    exact (map_fields law.toValOperations hg p).2.1
  obtain ⟨d,chart,hchart⟩ := Weak.functional_graph law A C (dComposed law.toValOperations) s total bound
  have dm := chart.toMap law.toValOperations
  have app (x) (hx : M.mem x A) : M.app d x = M.app g (M.app f x) := by
    have p := (hchart x hx _).mpr ⟨_,(hf.2 x hx).2,(hg.2 _ (hf.2 x hx).1).2⟩
    exact chart.app_eq law.toValOperations p
  refine ⟨d,dm,fun x y hx hy e => ?_,fun z hz => ?_⟩
  · exact fi _ _ hx hy (gi _ _ (hf.2 x hx).1 (hf.2 y hy).1
      ((app x hx).symm.trans (e.trans (app y hy))))
  · obtain ⟨y,hy,ey⟩ := go z hz
    obtain ⟨x,hx,ex⟩ := fo y hy
    exact ⟨x,hx,(app x hx).trans ((congrArg (M.app g) ex).trans ey)⟩

variable (cover : TransitiveCover V) (g : GenericOnAdd F)


private theorem qcheck_pair (x y : V.obj) :
    groundQuotientMap cover g (V.pair x y) = (cohenQuotientSets cover g).pair (groundQuotientMap cover g x) (groundQuotientMap cover g y) := by
  apply (concrete_cohen_val_operations cover g).ext
  intro z
  change g.mem z (groundQuotientMap cover g (V.pair x y)) ↔ g.mem z (cohenQuotientPair g _ _)
  refine (groundQuotientMap_members cover g (V.pair x y) z).trans ?_
  refine Iff.trans ?_ (cohen_quotient_pair_spec g (groundQuotientMap cover g x)
    (groundQuotientMap cover g y) z).symm
  constructor
  · rintro ⟨u,p,eq⟩
    exact ((V.laws.pair_spec _ _ _).mp p).elim (fun e => .inl (e ▸ eq.symm)) (fun e => .inr (e ▸ eq.symm))
  · rintro (e|e)
    · exact ⟨x,(V.laws.pair_spec _ _ _).mpr (.inl rfl),e.symm⟩
    · exact ⟨y,(V.laws.pair_spec _ _ _).mpr (.inr rfl),e.symm⟩

private theorem qcheck_ordered (x y : V.obj) :
    groundQuotientMap cover g (V.ordered x y) = (cohenQuotientSets cover g).ordered (groundQuotientMap cover g x) (groundQuotientMap cover g y) := by
  unfold Sets.ordered Sets.singleton
  rw [qcheck_pair,qcheck_pair,qcheck_pair]

private theorem qcheck_transitive {a : V.obj} (h : V.isTrans a) :
    (cohenQuotientSets cover g).isTrans (groundQuotientMap cover g a) := by
  intro x hx y hy
  obtain ⟨u,ua,rfl⟩ := (groundQuotientMap_members cover g a x).mp hx
  obtain ⟨v,vu,e⟩ := (groundQuotientMap_members cover g u y).mp hy
  exact (groundQuotientMap_members cover g a y).mpr ⟨v,h u ua v vu,e⟩

theorem cohen_checked_ordinal {a : V.obj} (h : V.Ordinal a) :
    (cohenQuotientSets cover g).Ordinal (groundQuotientMap cover g a) := by
  refine ⟨qcheck_transitive cover g h.1,?_ ,?_⟩
  · intro x hx
    obtain ⟨u,ua,rfl⟩ := (groundQuotientMap_members cover g a x).mp hx
    exact qcheck_transitive cover g (h.2.1 _ ua)
  · intro x y hx hy
    obtain ⟨u,ua,rfl⟩ := (groundQuotientMap_members cover g a x).mp hx
    obtain ⟨v,va,rfl⟩ := (groundQuotientMap_members cover g a y).mp hy
    rcases h.2.2 u v ua va with e|uv|vu
    · exact .inl (congrArg (groundQuotientMap cover g) e)
    · exact .inr (.inl ((groundQuotientMap_mem_iff cover g _ _).mpr uv))
    · exact .inr (.inr ((groundQuotientMap_mem_iff cover g _ _).mpr vu))

/-- Exact arbitrary-component edge readout on the checked image of a
ground function graph; any visible edge has genuine ground endpoints. -/
private theorem checked_map_entries {A B f : V.obj} (hf : V.Map f A B)
    (x y : g.Domain) :
    (cohenQuotientSets cover g).atPair (groundQuotientMap cover g f) x y ↔
      ∃ u, V.mem u A ∧ groundQuotientMap cover g u = x ∧ groundQuotientMap cover g (V.app f u) = y := by
  let E := cohenQuotientSets cover g
  let law := concrete_cohen_val_operations cover g
  change g.mem (E.ordered x y) (groundQuotientMap cover g f) ↔ _
  refine (groundQuotientMap_members cover g f (E.ordered x y)).trans ⟨?_,?_⟩
  · rintro ⟨r,rf,h⟩
    obtain ⟨u,hu,eq⟩ := hf.1 r rf
    rw [eq,qcheck_ordered cover g] at h
    obtain ⟨ux,uy⟩ := law.ordered_injective h
    exact ⟨u,hu,ux,uy⟩
  · rintro ⟨u,hu,ux,uy⟩
    exact ⟨V.ordered u (V.app f u),(hf.2 u hu).2,
      (qcheck_ordered cover g _ _).trans (congrArg₂ E.ordered ux uy)⟩

private theorem actual_label_graph {A : V.obj} (hA : V.isTrans A) :
    ∃ v : g.Domain, ∀ x y,
      (cohenQuotientSets cover g).atPair v x y ↔ ∃ u, V.mem u A ∧ groundQuotientMap cover g u = x ∧ g.name u = y := by
  let E := cohenQuotientSets cover g
  let law := concrete_cohen_val_operations cover g
  obtain ⟨C,AC⟩ := check_chart_exists V A hA
  obtain ⟨t,ht⟩ := raw_val_graph_exists V C
  refine ⟨g.name t,fun x y => ?_⟩
  have spec := transferred_val_graph (E := E) g (Equiv.refl g.Domain) (fun _ _ => Iff.rfl)
    cover law ht (E.ordered x y)
  change g.mem (E.ordered x y) (g.name t) ↔ _
  rw [← AC]
  refine spec.trans (exists_congr fun u => and_congr_right fun _ => ⟨?_,?_⟩)
  · intro e
    obtain ⟨xc,yc⟩ := law.ordered_injective e
    exact ⟨xc.symm,yc.symm⟩
  · rintro ⟨xc,yc⟩
    exact congrArg₂ E.ordered xc.symm yc.symm

private def Candidate (M : Sets.{0}) (f v x i : M.obj) : Prop :=
  ∃ z, M.atPair f z i ∧ M.atPair v z x

private theorem dCandidate (law : ValOperations M) (f v x i : Nat) :
    Weak.D M (fun s => Candidate M (s f) (s v) (s x) (s i)) := by
  unfold Candidate
  apply Weak.D.some
  exact (Weak.D.atPair law (f+1) 0 (i+1)).both (Weak.D.atPair law (v+1) 0 (x+1))

private def MinimumCandidate (M : Sets.{0}) : Weak.Relation M :=
  fun s x i => Candidate M (s 0) (s 1) x i ∧
    ∀ j, Candidate M (s 0) (s 1) x j → ¬ M.mem j i

private theorem dMinimumCandidate (law : ValOperations M) : Weak.Coded M (MinimumCandidate M) := by
  intro ι x i
  unfold MinimumCandidate
  apply Weak.D.both (dCandidate law (ι 0) (ι 1) x i)
  apply Weak.D.every
  exact (dCandidate law (ι 0+1) (ι 1+1) (x+1) 0).imp (Weak.D.atom M 0 (i+1)).neg

private theorem unique_minimum_candidate (law : Weak.Fragment M) {k f v x : M.obj}
    (hk : M.Ordinal k) (bound : ∀ j, Candidate M f v x j → M.mem j k)
    (h : ∃ j, Candidate M f v x j) :
    ∃! i, MinimumCandidate M (push f (Weak.env v)) x i := by
  obtain ⟨B,c⟩ := Weak.cut law k (push f (push v (Weak.env x))) _
    (dCandidate law.toValOperations 1 2 3 0)
  have read (j) : M.mem j B ↔ M.mem j k ∧ Candidate M f v x j := c j
  obtain ⟨u,hu⟩ := h
  have uB := (read u).mpr ⟨bound u hu,hu⟩
  obtain ⟨i,ib,min⟩ := law.foundation B (Weak.nonempty_ne law uB)
  obtain ⟨ik,ih⟩ := (read i).mp ib
  have selected : MinimumCandidate M (push f (Weak.env v)) x i :=
    ⟨ih,fun j jh ji => min j ji ((read j).mpr ⟨bound j jh,jh⟩)⟩
  refine ⟨i,selected,fun j hj => ?_⟩
  rcases hk.2.2 j i (bound j hj.1) ik with e|ji|ij
  · exact e
  · exact (selected.2 j hj.1 ji).elim
  · exact (hj.2 i ih ij).elim

/-- Actual same-quotient injection of any represented set into a checked
ground ordinal, in fact a bijection onto a genuine subset of it. -/
theorem cohen_quotient_ground_labels (x : g.Domain) :
    ∃ k R, (cohenQuotientSets cover g).Ordinal k ∧ (cohenQuotientSets cover g).sub R k ∧ (cohenQuotientSets cover g).Equinum x R := by
  let E := cohenQuotientSets cover g
  let law := Weak.concrete_fragment cover g
  revert x
  intro y
  refine Quotient.inductionOn y ?_
  intro a
  obtain ⟨A,tr,cap⟩ := cover (BinaryNames.childBound V a)
  obtain ⟨k,hk,f,hf,fi,_⟩ := V.laws.choice A
  obtain ⟨v,vg⟩ := actual_label_graph cover g tr
  let κ := groundQuotientMap cover g k
  let fc := groundQuotientMap cover g f
  let b := g.name a
  let s := push fc (Weak.env (M := E) v)
  have hκ : E.Ordinal κ := cohen_checked_ordinal cover g hk
  have read (x i : E.obj) : Candidate E fc v x i ↔ ∃ u, V.mem u A ∧
      g.name u = x ∧ groundQuotientMap cover g (V.app f u) = i := by
    constructor
    · rintro ⟨z,fz,vz⟩
      obtain ⟨u,hu,uz,ui⟩ := (checked_map_entries cover g hf z i).mp fz
      obtain ⟨w,_,wz,wx⟩ := (vg z x).mp vz
      have uw := groundQuotientMap_injective cover g (uz.trans wz.symm)
      exact ⟨u,hu,uw.symm ▸ wx,ui⟩
    · rintro ⟨u,hu,ux,ui⟩
      exact ⟨groundQuotientMap cover g u,(checked_map_entries cover g hf _ _).mpr ⟨u,hu,rfl,ui⟩,
        (vg _ _).mpr ⟨u,hu,rfl,ux⟩⟩
  have bound (x i : E.obj) (h : Candidate E fc v x i) : E.mem i κ := by
    obtain ⟨u,hu,_,e⟩ := (read x i).mp h
    exact e ▸ (groundQuotientMap_mem_iff cover g _ _).mpr (hf.2 u hu).1
  have exist (x : E.obj) (hx : E.mem x b) : ∃ i, Candidate E fc v x i := by
    obtain ⟨u,p,_,h,eq⟩ := (g.members x a).mp hx
    have uA := tr _ cap u (BinaryNames.childBound_has h)
    exact ⟨_,(read x _).mpr ⟨u,uA,eq,rfl⟩⟩
  have total (x : E.obj) (hx : E.mem x b) : ∃! i, MinimumCandidate E s x i :=
    unique_minimum_candidate law hκ (bound x) (exist x hx)
  obtain ⟨G,chart,edges⟩ := Weak.functional_graph law b κ (dMinimumCandidate law.toValOperations) s total
    (fun x i _ h => bound x i h.1)
  have gm := chart.toMap law.toValOperations
  have inj : E.InjOn G b := by
    intro x y hx hy eq
    have candX := ((edges x hx _).mp (gm.2 _ hx).2).1
    have candY := ((edges y hy _).mp (gm.2 _ hy).2).1
    obtain ⟨u,hu,ux,ui⟩ := (read _ _).mp candX
    obtain ⟨w,hw,wy,wi⟩ := (read _ _).mp candY
    have aeq := groundQuotientMap_injective cover g (ui.trans (eq.trans wi.symm))
    exact ux.symm.trans ((congrArg g.name (fi u w hu hw aeq)).trans wy)
  obtain ⟨R,code⟩ := Weak.cut law κ (Weak.env G) (fun e => ∃ z, E.atPair (e 1) z (e 0))
    (Weak.D.some (Weak.D.atPair law.toValOperations 2 0 1))
  have image (i) : E.mem i R ↔ E.mem i κ ∧ ∃ z, E.atPair G z i := code i
  refine ⟨κ,R,hκ,fun i hi => ((image i).mp hi).1,G,⟨gm.1,?_⟩,inj,?_⟩
  · intro z zb
    have old := gm.2 z zb
    exact ⟨(image _).mpr ⟨old.1,z,old.2⟩,old.2⟩
  · intro i hi
    obtain ⟨_,z,entry⟩ := (image i).mp hi
    exact ⟨z,(chart.fields law.toValOperations entry).1,chart.app_eq law.toValOperations entry⟩

/-- Literal Choice field of the original Sets.ZFC structure on the
actual concrete Cohen quotient. Each internal set is bijective with
an actual internal ordinal. No quotient choice premise is used. -/
theorem concrete_cohen_choice (a : (cohenQuotientSets cover g).obj) :
    ∃ b, (cohenQuotientSets cover g).Ordinal b ∧ (cohenQuotientSets cover g).Equinum a b := by
  obtain ⟨k,R,hk,hR,ar⟩ := cohen_quotient_ground_labels cover g a
  obtain ⟨b,hb,rb⟩ := Weak.subordinal_equinum_ordinal (Weak.concrete_fragment cover g) hk hR
  exact ⟨b,hb,weak_equinum_trans (Weak.concrete_fragment cover g) ar rb⟩

theorem concrete_ordinary_filter_choice (cover : TransitiveCover V) (F : GenericFilter V) :
    let g := BinaryNames.ordinary_cohen_filter_is_truth_ready cover F
    ∀ a : (cohenQuotientSets cover g).obj,
      ∃ b, (cohenQuotientSets cover g).Ordinal b ∧ (cohenQuotientSets cover g).Equinum a b :=
  concrete_cohen_choice cover (BinaryNames.ordinary_cohen_filter_is_truth_ready cover F)

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.cohen_checked_ordinal
#print axioms IU16410.CohenRealization.cohen_quotient_ground_labels
#print axioms IU16410.CohenRealization.concrete_cohen_choice
#print axioms IU16410.CohenRealization.concrete_ordinary_filter_choice
