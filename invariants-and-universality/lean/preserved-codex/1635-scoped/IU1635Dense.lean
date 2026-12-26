import IU1635Iteration
import IU1635Powers

/-! The explicit data have size θ and are forced to be short-closed.
Both assertions concern the named order in the preparation extension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

theorem data_bound (h : Hyp (succ ν) θ ν) : #(Data θ ν) ≤ θ := by
  let f : ((V × V) ⊕ V) → Atom
    | .inl (x,y) => .image x y
    | .inr x => .outside x
  have hf : Function.Surjective f := by
    rintro (⟨x,y⟩|⟨x⟩)
    · exact ⟨Sum.inl (x,y),rfl⟩
    · exact ⟨Sum.inr x,rfl⟩
  have hv : #V ≤ θ := (mk_ord_toType _).trans_le h.large.le
  have ha : #Atom ≤ θ := by
    apply (mk_le_of_surjective hf).trans
    rw [mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_max _ _).trans (max_le (max_le (prod_bound h.big hv hv) hv) h.big)
  let code (d : Data θ ν) :
      FirstGraph V ν × {s : Set (T × Atom) // #s ≤ succ ν} :=
    (d.graph,⟨d.entries,d.small.le.trans h.nu.le⟩)
  have hi : Function.Injective code := by
    rintro ⟨x,a,ha⟩ ⟨y,b,hb⟩ e
    have eg : x = y := congrArg Prod.fst e
    have es : a = b := congrArg (fun z => z.2.val) e
    subst x a
    rfl
  exact (mk_le_of_injective hi).trans (prod_bound h.big
    ((firstGraph_card_le h.reg (h.gch ν h.reg.aleph0_le)).trans h.large.le)
    (h.smallSets (prod_bound h.big (mk_ord_toType _).le ha)))

theorem full_bound (g : Gates θ ν) (h : Hyp (succ ν) θ ν) : #(g.Full) ≤ θ :=
  (mk_subtype_le _).trans (prod_bound h.big (prep_size h).le (data_bound h))

theorem live_of_legal {p : P} {d : Data θ ν} (h : g.Legal p d) : condition p ≤ g.live d :=
  le_iSup_of_le (⟨p,h⟩ : {p // g.Legal p d}) le_rfl

theorem lower_prep {p q : P} {d : Data θ ν} (h : g.Legal p d) (hq : q ≤ p) : g.Legal q d :=
  fun i a ha => ⟨(g.one i a).lower (show (q,cut i d) ≤ (p,cut i d) from ⟨hq,le_rfl⟩)
    (h i a ha).1, fun b hb => (g.two i a b).lower
      (show (q,cut i d) ≤ (p,cut i d) from ⟨hq,le_rfl⟩) ((h i a ha).2 b hb)⟩

theorem refine_live {p : P} {d : Data θ ν} (h : condition p ≤ g.live d) :
    ∃ q ≤ p, g.Legal q d := by
  obtain ⟨q,hq,u,hu⟩ := condition_choose h
  obtain ⟨r,hr,hr'⟩ := (lower_mem_double _ _).mp ((condition_le_iff _ _).mp hu) q le_rfl
  exact ⟨r,hr.trans hq,lower_prep u.property hr'⟩

theorem size (h : Hyp (succ ν) θ ν) (hs : g.Signed) : g.Size := by
  classical
  let x := Classical.choice (stage_nonempty_of_regular (isRegular_succ h.reg.aleph0_le))
  let f (i : T) : Data θ ν := ⟨emptyFirstGraph h.reg,{(i,.outside x)},
    by rw [mk_singleton]; exact one_lt_aleph0.trans_le h.reg.aleph0_le⟩
  have hi : Function.Injective f := by
    intro i j e
    have he : ({(i,ExactAtom.outside x)} : Set (T × Atom)) = {(j,.outside x)} :=
      congrArg Data.entries e
    exact congrArg Prod.fst (singleton_injective he)
  refine ⟨data_bound h,⟨f,hi⟩,?_⟩
  intro i
  obtain ⟨H,M,R,_,_,_,_,hstage⟩ := hs i
  apply eq_top_of_all_roSet
  intro p
  apply (condition_le_iff _ _).mp
  apply live_of_legal
  change g.Legal p (f i)
  have hh : ∀ z, z ∉ (cut i (f i)).entries := by
    rintro z ⟨hz,hz'⟩
    have he : z = (i,.outside x) := hz
    subst z
    exact lt_irrefl _ hz'
  let q : g.Before i := ⟨(p,cut i (f i)),fun z hz => (hh z hz).elim,
    fun _ _ hz => (hh _ hz).elim⟩
  intro j a ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (j,a) = (i,.outside x) from ha)
  refine ⟨((hstage q).1 _).mpr (by rw [stageOneTest]; exact le_top),?_⟩
  intro b hb
  have he := (Prod.mk.inj (show (_,b) = (_,.outside x) from hb)).2
  subst b
  exact ((hstage q).2 _ _).mpr (by rw [stageTwoTest]; exact le_top)

theorem cut_mono (i : T) {x y : Data θ ν} (h : x ≤ y) : cut i x ≤ cut i y :=
  ⟨h.1,fun _ h' => ⟨h.2 h'.1,h'.2⟩⟩

theorem chain_union (h : ν.IsRegular) {o : Ordinal.{u}} (ho : o.card < ν)
    (x : o.ToType → Data θ ν) (hx : Antitone x) :
    ∃ w, (∀ i, w ≤ x i) ∧ ∀ p : P, (∀ i, g.Legal p (x i)) → g.Legal p w := by
  have hi := (mk_toType o).trans_lt ho
  let f := graphUnion h hi (fun i => (x i).graph)
  let w : Data θ ν := ⟨f, ⋃ i, (x i).entries,
    (card_iUnion_lt_iff_forall_of_isRegular h hi).mpr fun i => (x i).small⟩
  have hw (i : o.ToType) : w ≤ x i :=
    ⟨graphUnion_stronger h hi (fun i => (x i).graph) (fun j k =>
      ⟨max j k,(hx (le_max_left _ _)).1,(hx (le_max_right _ _)).1⟩) i,
      subset_iUnion (fun j => (x j).entries) i⟩
  refine ⟨w,hw,?_⟩
  intro p hp k a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  have le (j : o.ToType) : (p,cut k w) ≤ (p,cut k (x j)) := ⟨le_rfl,cut_mono _ (hw j)⟩
  refine ⟨(g.one k a).lower (le i) (hp i k a hi).1,?_⟩
  intro b hb
  obtain ⟨j,hj⟩ := mem_iUnion.mp hb
  exact (g.two k a b).lower (le (max i j)) ((hp _ k a ((hx (le_max_left _ _)).2 hi)).2 b
    ((hx (le_max_right _ _)).2 hj))

theorem closed (g : Gates θ ν) (h : ν.IsRegular) : g.Closed := by
  intro o ho a c ht ha p hp
  apply (roSet_iSup _ _).mpr
  intro r hr
  have hr' := (condition_mono hr).trans ((condition_le_iff _ _).mpr hp)
  have hi := (mk_toType o).trans_lt ho
  have hc : SparseSpectrum.ClosedBelow ν P := coherent_rows_closed_short h
  obtain ⟨q,hq,x,hx⟩ := decide_dependent_short hc hi _ (fun i => (a i).piece) r
    (fun i => by rw [(a i).total]; exact le_top)
  have hqc : condition q ≤ c := (condition_mono hq).trans hr'
  have anti : Antitone x := by
    intro i j hij
    exact ha i j hij _ _ (fun he => no_bottom q ((le_inf (le_inf hqc (hx i)) (hx j)).trans_eq he))
  have hv (i : o.ToType) : condition q ≤ g.live (x i) := (le_inf hqc (hx i)).trans (ht i _)
  obtain ⟨s,_,hs⟩ := meet_small_dense (ShelahDensity.below_closed hc q) hi
    (fun i (z : Iic q) => g.Legal z.val (x i)) (fun i z => by
      obtain ⟨w,hw,hl⟩ := refine_live ((condition_mono z.property).trans (hv i))
      exact ⟨⟨w,hw.trans z.property⟩,hw,hl⟩) (fun _ _ _ h' hl => lower_prep hl h') ⟨q,show q ≤ q from le_rfl⟩
  obtain ⟨w,hw,hw'⟩ := chain_union (g := g) h ho x anti
  refine ⟨s.val,s.property.trans hq,w,(condition_le_iff _ _).mp (le_inf
    (live_of_legal (hw' s.val hs)) ?_)⟩
  exact le_iInf fun i => le_iSup_of_le ⟨x i,hw i⟩ ((condition_mono s.property).trans (hx i))

end Gates
end IU1635
