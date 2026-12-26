import IU1635Reduction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

variable {P C : Type u} [Preorder P] [Preorder C]
local notation "V" => Stage (succ ν)
local notation "I" => Stage ν
local notation "T" => Stage θ
local notation "U" => TopRows T ν
local notation "L" => Row T V ν
local notation "B" => PosetRO P
namespace Joint
variable (e : P ≃o C × Prep θ ν)

def word (a : T) (b : V) : B :=
  regularOpenOfLower {p | b ∈ (low e p).value a}
    (fun _ _ h hb => value_mono (low_mono e h) a hb)

theorem word_pos {a : T} {b : V} {p : P} (h : b ∈ (low e p).value a) :
    condition p ≤ word e a b := by
  rw [condition_le_iff]
  apply (mem_regularOpenOfLower _ _ _).2
  exact fun r hr => ⟨r,le_rfl,value_mono (low_mono e hr) a h⟩

theorem word_neg {a : T} {b : V} {p : P} (h : ∀ q ≤ p, b ∉ (low e q).value a) :
    condition p ≤ (word e a b)ᶜ := by
  rw [condition_le_iff]
  apply (lower_mem_hnot _ _).2
  intro r hr h'
  obtain ⟨s,hs,hb⟩ := (mem_regularOpenOfLower _ _ _).1 h' r le_rfl
  exact h s (hs.trans hr) hb

theorem fresh_top (h : Hyp (succ ν) θ ν) (p : P) {a : T} (ha : a ∉ (top e p).dom)
    (S : Set V) (hs : #S < succ ν) :
    ∃ q ≤ p, S ⊆ (top e q).value a := by
  let t := addClone h.omega (top e p) a S hs
  have ht : t ≤ top e p := clone_le _ _ _ _ ha
  have hl : CoversLower t (low e p) := fun i => ((e p).2.property i).trans (value_mono ht i)
  refine ⟨pack e (e p).1 t _ hl,pack_le _ le_rfl ht le_rfl,?_⟩
  rw [top,read_pack]
  exact (clone_here h.omega (top e p) a S hs).symm.subset

/-- A set of retained decisions can represent an event locally. This
allows the probe support to be chosen after a top refinement. -/
theorem local_read {R : Set P} (hc : IU1637.Complete R) (p : P) (D : B)
    (hd : ∀ r ≤ p, ∃ s ≤ r, ∃ u : R, s ≤ u.val ∧
      (condition u.val ≤ D ∨ condition u.val ≤ Dᶜ)) :
    ∃ E : B, IU1637.Readable R E ∧ condition p ⊓ D = condition p ⊓ E := by
  let J : Set (↥R) := {u | condition u.val ≤ D}
  have hJ : IsLowerSet J := fun u v hv hu => (condition_mono (show v.val ≤ u.val from hv)).trans hu
  let d := regularOpenOfLower J hJ
  let E := IU1637.interpret R d
  refine ⟨E,⟨d,rfl⟩,(ShelahActual.equivBool_context ..).mp ?_⟩
  rw [condition_le_iff]
  apply (regularize_roSet _ _).mp
  intro r hr
  obtain ⟨s,hs,u,hu,hsign⟩ := hd r hr
  refine ⟨s,hs,(condition_le_iff _ _).mp ?_⟩
  refine (condition_mono hu).trans ((ShelahActual.equivBool_context ..).mpr ?_)
  rcases hsign with h | h
  · have he : condition u.val ≤ E := IU1637.interpret_at
      ((condition_le_iff u d).mpr ((mem_regularOpenOfLower _ _ _).mpr
        fun v hv => ⟨v,le_rfl,hJ hv h⟩))
    rw [inf_eq_left.mpr h,inf_eq_left.mpr he]
  · have hn : condition u ≤ dᶜ := by
      rw [condition_le_iff]
      apply (lower_mem_hnot _ _).mpr
      intro v hv hv'
      obtain ⟨w,hw,hw'⟩ := (mem_regularOpenOfLower _ _ _).mp hv' v le_rfl
      have hwu : w.val ≤ u.val := hw.trans hv
      exact no_bottom w.val ((le_inf (show condition w.val ≤ D from hw')
        ((condition_mono hwu).trans h)).trans_eq inf_compl_eq_bot)
    have he := IU1637.interpret_at hn
    rw [IU1637.interpret_compl hc] at he
    exact (disjoint_iff.mp (le_compl_iff_disjoint_right.mp h)).trans
      (disjoint_iff.mp (le_compl_iff_disjoint_right.mp he)).symm

def LocalDecision (K : Set T) (p : P) (D : B) : Prop :=
  ∀ r ≤ p, ∃ s ≤ r, ∃ u : P, s ≤ u ∧ rows e u ⊆ K ∧
    (condition u ≤ D ∨ condition u ≤ Dᶜ)

/-- The fresh erased row and the distinguished row share the point
in precisely one variant. Their top and retained lower parts agree.
Use §16.3.7's checked contradiction on the common retained order. -/
theorem disagree (h : Hyp (succ ν) θ ν) {K : Set T} (hk : #K < θ) {a : T} (ha : a ∉ K)
    {b : V} {p : P} (ht : b ∈ (top e p).value a) (hb : b ∉ payload (low e p))
    {D : B} (hd : LocalDecision e K p D) (he : condition p ≤ biimp (word e a b) D) : False := by
  classical
  let Bad := insert a (K ∪ (top e p).dom ∪ rows e p)
  have hbad : #Bad < θ := insert_card_lt h.big
    ((mk_union_le _ _).trans_lt (add_lt_of_lt h.big
      ((mk_union_le _ _).trans_lt (add_lt_of_lt h.big hk ((top e p).dom_small.trans h.large)))
      ((low e p).dom_small.trans (h.nu.trans h.large)))) _
  obtain ⟨x,hx⟩ := fresh (hbad.trans_eq (mk_ord_toType θ).symm)
  simp only [Bad, mem_insert_iff,mem_union,not_or] at hx
  let J : Set T := {a,x}ᶜ
  have hj : #(Jᶜ : Set T) < θ := by
    rw [show Jᶜ = {a,x} from compl_compl _]
    exact insert_card_lt h.big (by rw [mk_singleton]; exact one_lt_aleph0.trans_le h.big) _
  have hsub : K ⊆ J := by
    intro y hy hy'
    rcases hy' with hy'|hy' <;> subst y
    · exact ha hy
    · exact hx.2.1.1 hy
  have hsingle : #({b} : Set V) < succ ν := by rw [mk_singleton]; exact one_lt_aleph0.trans_le h.omega
  let t := addClone h.omega (top e p) x {b} hsingle
  have htp : t ≤ top e p := clone_le _ _ _ _ hx.2.1.2
  let l : Thinning t.value ν :=
    ⟨low e p,fun z => ((e p).2.property z).trans (value_mono htp z)⟩
  have hbx : b ∈ t.value x := by unfold t; rw [clone_here]; exact mem_singleton _
  obtain ⟨l₀,l₁,h₀,h₁,j₀,j₁,n₀,n₁⟩ := raw_omitted_bit_variants h.reg.aleph0_le
    (K := J) l (a := a) (e := x) (by simp [J]) (by simp [J]) hx.1 hx.2.2 hb
    (value_mono htp a ht) hbx
  let p₀ := pack e (e p).1 t l₀.val l₀.property
  let p₁ := pack e (e p).1 t l₁.val l₁.property
  have hp₀ : p₀ ≤ p := pack_le _ le_rfl htp h₀
  have hp₁ : p₁ ≤ p := pack_le _ le_rfl htp h₁
  have re₀ : e p₀ = _ := read_pack e (e p).1 t l₀.val l₀.property
  have re₁ : e p₁ = _ := read_pack e (e p).1 t l₁.val l₁.property
  have hneg : condition p₀ ≤ (word e a b)ᶜ := by
    apply word_neg
    intro r hr hbr
    have hr' : low e r ≤ l₀.val := by
      have hr'' := low_mono e hr
      unfold low at hr''
      rw [re₀] at hr''
      exact hr''
    let v : L := ⟨(low e r).dom, fun i => (low e r).value i ∩ t.value i,
      (low e r).dom_small, fun i =>
        (mk_le_mk_of_subset inter_subset_left).trans_lt ((low e r).value_small i),
      fun i hi => by rw [(low e r).off_dom i hi,empty_inter]⟩
    have hv : v ≤ l₀.val := by
      have hsub (i : T) : l₀.val.value i ⊆ v.value i :=
        fun _ hy => ⟨value_mono hr' i hy,l₀.property i hy⟩
      refine ⟨hr'.1,hsub,?_⟩
      intro i hi j hj hij
      exact Subset.antisymm (fun y hy => (show y ∈ l₀.val.value i ∩ l₀.val.value j by
        rw [← lock hr' hi hj hij]
        exact ⟨hy.1.1,hy.2.1⟩)) (inter_subset_inter (hsub i) (hsub j))
    exact n₀ ⟨v,fun _ => inter_subset_right⟩ hv ⟨hbr,value_mono htp a ht⟩
  have hpos : condition p₁ ≤ word e a b := by
    apply word_pos
    rw [low,re₁]
    exact n₁ _ le_rfl
  obtain ⟨q,hq₀,hq₁⟩ := common e h hj (p := p₀) (q := p₁)
    (by rw [re₀,re₁]) (by rw [top,top,re₀,re₁])
    (by
      rw [low,low,re₀,re₁]
      exact congrArg (fun z : Retained t.value ν J => z.val.val) (j₀.trans j₁.symm))
  obtain ⟨E,hE,heq⟩ := local_read (complete e h hj) p D (by
    intro r hr
    obtain ⟨s,hs,u,hu,hk',hd'⟩ := hd r hr
    exact ⟨s,hs,⟨u,hk'.trans hsub⟩,hu,hd'⟩)
  have he' : condition p ≤ biimp (word e a b) E :=
    (ShelahActual.equivBool_context ..).mpr (((ShelahActual.equivBool_context ..).mp he).trans heq)
  exact IU1637.split_contradiction (complete e h hj) hq₀ hq₁ hE hneg hpos
    ((condition_mono hp₀).trans he') ((condition_mono hp₁).trans he')

end Joint
end IU1635
