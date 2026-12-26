import IU1636HostWindows
import Problems1645

/-! The one-interval argument with genuinely moving addresses. Both
the candidate list and its embeddings can depend on the generic. -/
noncomputable section
namespace IU.Model1636.Hosts
open Steps Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount Order Set
open ShelahActual EastonBV EastonBV.Name IU.Root.Ch17.JointGroups LockedRows
abbrev V := Stage lam
abbrev N := Stage nu
abbrev T := Stage theta
abbrev TestIndex := V × V × Option Bool
def rankOf (i : TestIndex) : V := max i.1 i.2.1

theorem ranks_small (x : V) : #{j // rankOf j ≤ x} ≤ nu := by
  let : NoMaxOrder V := Cardinal.noMaxOrder uncountable_lam.le
  obtain ⟨z,hz⟩ := exists_gt x
  have h : #(Iic x) ≤ nu := lt_succ_iff.mp ((mk_le_mk_of_subset
    (show Iic x ⊆ Iio z from fun _ hy => lt_of_le_of_lt hy hz)).trans_lt
      ((stage_initial_small z).trans_eq succ_nu.symm))
  let f (j : {j // rankOf j ≤ x}) : Iic x × Iic x × Option Bool :=
    (⟨j.val.1,(le_max_left _ _).trans j.property⟩,
     ⟨j.val.2.1,(le_max_right _ _).trans j.property⟩,j.val.2.2)
  have hf : Function.Injective f := by
    intro j k e
    exact Subtype.ext (congrArg (fun w : Iic x × Iic x × Option Bool =>
      (w.1.val,w.2.1.val,w.2.2)) e)
  have hm := aleph0_lt_aleph_one.le
  exact (mk_le_of_injective hf).trans (IU1635.prod_bound hm h (IU1635.prod_bound hm h
    ((show #(Option Bool) ≤ ℵ₀ from mk_le_aleph0).trans hm)))

variable {A : Type} [CompleteBooleanAlgebra A]
abbrev Sequence (A : Type) [CompleteBooleanAlgebra A] := V → Index A V
structure Diagram (A : Type) where
  edge : Bool → V → V → A
  triple : V → V → V → A

def Diagram.Excludes (H : Diagram A) (p : A) : Prop :=
  ∀ q ≤ p, ∀ x y z w, q ≤ H.edge false x y → q ≤ H.edge true y z →
    q ≤ H.edge true y w → q ≤ H.triple x z w → q ≤ ⊥

def tag (L : Ladder) := intervalDistinctTags regular_lam nu_lt_lam L.ladder

def bit (s : N → A) (ξ : N) (b : Bool) := if b then s ξ else (s ξ)ᶜ

def inside (L : Ladder) (i : V) (ξ : N) := Ioo (L.ladder i ξ) (L.ladder i (succ ξ))

structure Recorded (H : Diagram A) (L : Ladder) (p : A) (s : N → A) (a : Sequence A) : Prop where
  edge : ∀ q ≤ p, ∀ i ξ b j, j ∈ inside L i ξ → q ≤ bit s ξ b →
    ∀ x w, q ≤ (a j).piece x → q ≤ (a (tag L i)).piece w → q ≤ H.edge b x w
  triple : ∀ q ≤ p, ∀ i ξ j k, j ∈ inside L i ξ → k ∈ inside L i ξ → j < k →
    q ≤ (s ξ)ᶜ → ∀ x z w, q ≤ (a j).piece x → q ≤ (a k).piece z →
      q ≤ (a (tag L i)).piece w → q ≤ H.triple x z w

def search (H : Diagram A) (a : Sequence A) (i : TestIndex) (j : V) : A :=
  match i.2.2 with
  | none => (a i.1).piece j
  | some b => if i.1 < j then ⨆ y, (a j).piece y ⊓ H.edge b i.2.1 y else ⊥

variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

variable {p q : A} {a : Sequence A} {H : Diagram A} {γ : V}

theorem readBelow (hr : Reflects p rankOf (search H a) γ) (hq : ⊥ < q) (hp : q ≤ p)
    {i : V} (hi : i < γ) :
    ∃ r : A, ⊥ < r ∧ r ≤ q ∧ ∃ x, x < γ ∧ r ≤ (a i).piece x := by
  have h : p ⊓ (⨆ x, (a i).piece x) ≤ ⨆ x : Iio γ, (a i).piece x.val :=
    hr (i,i,none) (max_lt hi hi)
  rw [(a i).total,inf_top_eq] at h
  obtain ⟨r,h1,h2,x,hx⟩ := pick hq (hp.trans h)
  exact ⟨r,h1,h2,x.val,x.property,hx⟩

theorem reflectEdge (hr : Reflects p rankOf (search H a) γ) (hq : ⊥ < q) (hp : q ≤ p)
    {i x k w : V} {b : Bool} (hi : i < γ) (hx : x < γ) (hk : γ < k)
    (hw : q ≤ (a k).piece w) (he : q ≤ H.edge b x w) :
    ∃ r : A, ⊥ < r ∧ r ≤ q ∧ ∃ j, i < j ∧ j < γ ∧
      ∃ y, r ≤ (a j).piece y ∧ r ≤ H.edge b x y := by
  have hs := hr (i,x,some b) (max_lt hi hx)
  have h : q ≤ search H a (i,x,some b) k := by
    simp only [search,ite_eq_left (hi.trans hk)]
    exact le_iSup_of_le w (le_inf hw he)
  obtain ⟨r,h1,h2,j,hj⟩ := pick hq ((le_inf hp (le_iSup_of_le k h)).trans hs)
  simp only [search] at hj
  split at hj
  · rename_i hlt
    obtain ⟨t,h3,h4,y,hy⟩ := pick h1 hj
    exact ⟨t,h3,h4.trans h2,j.val,hlt,j.property,y,hy.trans inf_le_left,hy.trans inf_le_right⟩
  · exact (h1.not_ge hj).elim

variable {L : Ladder} {s t : N → A} {c : Sequence A} {i w : V}

structure Ticket (H : Diagram A) (L : Ladder) (p : A) (s : N → A)
    (a : Sequence A) (i w : V) : Prop where
  recorded : Recorded H L p s a
  reflects : ∀ ξ, Reflects p rankOf (search H a) (L.ladder i ξ)
  last : p ≤ (a (tag L i)).piece w

theorem oneWay {p' : A} (hp : Ticket H L p s a i w) (hq : Ticket H L q t c i w)
    (hex : H.Excludes p') (hsub : p ≤ p') (r : A) (hr : ⊥ < r) (h1 : r ≤ p)
    (h2 : r ≤ q) (ξ : N) (hs : r ≤ (s ξ)ᶜ) (ht : r ≤ t ξ) : False := by
  let : NoMaxOrder N := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have hm := L.mono i (lt_succ ξ)
  have hk := intervalDistinctTags_above regular_lam nu_lt_lam L.ladder i (succ ξ)
  obtain ⟨u,hu,hu'⟩ := interval_between_limit hm (L.limit i (succ ξ))
  obtain ⟨d,hd,hdl,x,hx,hx'⟩ := readBelow (hp.reflects (succ ξ)) hr h1 hu'
  have hA := hp.recorded.edge d (hdl.trans h1) i ξ false u ⟨hu,hu'⟩ (hdl.trans hs) x w hx'
    ((hdl.trans h1).trans hp.last)
  obtain ⟨v,hv,hvd,j,huj,hj,y,hy,hxy⟩ := reflectEdge (hq.reflects (succ ξ)) hd
    (hdl.trans h2) hu' hx hk ((hdl.trans h2).trans hq.last) hA
  have hvr := hvd.trans hdl
  obtain ⟨b,hb,hbv,y',hy',hyy⟩ := readBelow (hq.reflects (succ ξ)) hv (hvr.trans h2) hj
  have hey : y = y' := by
    by_contra hne
    exact hb.not_ge ((le_inf (hbv.trans hy) hyy).trans (disjoint_iff_inf_le.mp ((c j).apart hne)))
  subst y'
  have hB := hq.recorded.edge v (hvr.trans h2) i ξ true j ⟨hu.trans huj,hj⟩ (hvr.trans ht) y w hy
    ((hvr.trans h2).trans hq.last)
  obtain ⟨m,hm',hmb,k,hjk,hk',z,hz,hyz⟩ := reflectEdge (hp.reflects (succ ξ)) hb
    ((hbv.trans hvr).trans h1) hj hy' hk (((hbv.trans hvr).trans h1).trans hp.last) (hbv.trans hB)
  have hmv := hmb.trans hbv
  have hmr := hmv.trans hvr
  have hmp := hmr.trans h1
  have hZ := hp.recorded.triple m hmp i ξ u k ⟨hu,hu'⟩ ⟨(hu.trans huj).trans hjk,hk'⟩
    (huj.trans hjk) (hmr.trans hs) x z w ((hmv.trans hvd).trans hx') hz (hmp.trans hp.last)
  exact hm'.not_ge (hex m (hmp.trans hsub) x y z w (hmv.trans hxy) hyz (hmv.trans hB) hZ)

theorem collide {u p q : D} {H : Diagram D} {s t : N → D} {a c : Sequence D} (hp : Ticket H L p s a i w) (hq : Ticket H L q t c i w)
    (hex : H.Excludes u) (hpu : p ≤ u) (hqu : q ≤ u) :
    p ⊓ q ≤ IU1635.sameBits (Pair F e) s t := by
  have imp {p q : D} {s t : N → D} {a c : Sequence D}
      (h1 : Ticket H L p s a i w) (h2 : Ticket H L q t c i w) (h : p ≤ u) (ξ : N) :
      (p ⊓ q) ⊓ t ξ ≤ s ξ := by
    rw [← compl_compl (s ξ),le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    by_contra hn
    exact oneWay h1 h2 hex h _ (lt_iff_le_not_ge.mpr ⟨bot_le,hn⟩)
      (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans (inf_le_left.trans inf_le_right)) ξ inf_le_right
      (inf_le_left.trans inf_le_right)
  refine le_iInf fun ξ => (equivBool_context ..).mpr (le_antisymm
    (le_inf inf_le_left ?_) (le_inf inf_le_left (imp hp hq hpu ξ)))
  rw [inf_comm p q]
  exact imp hq hp hqu ξ

theorem thinning {I : Type} (hcc : IU1635.CC (Pair F e) lam) (hi : #I ≤ lam)
    (f : T → I) (p : T → D) (hn : ∀ k, ⊥ < p k) :
    ∃ k l, k < l ∧ f k = f l ∧ ¬ Disjoint (p k) (p l) := by
  by_contra! h
  let S (i : I) := {k : T | f k = i}
  have hb (i : I) : #(S i) ≤ lam := by
    let g (k : S i) := p k.val
    have hd {k l : S i} (ne : k ≠ l) : Disjoint (g k) (g l) :=
      (lt_or_gt_of_ne ne).elim (fun z => h _ _ z (k.property.trans l.property.symm))
        (fun z => (h _ _ z (l.property.trans k.property.symm)).symm)
    have hinj : Function.Injective g := by
      intro k l he
      by_contra hn'
      have hdd := hd hn'
      rw [← he,disjoint_self] at hdd
      exact (hn k).ne' hdd
    rw [← mk_range_eq _ hinj]
    apply lt_succ_iff.mp
    apply ro_cc hcc
    · rintro ⟨k,hk⟩
      exact (hn k).ne' hk
    · rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩ ne
      exact hd (fun h' => ne (congrArg g h'))
  have ht := IU1635.union_bound uncountable_lam.le hi hb
  have hu : ⋃ i, S i = Set.univ := eq_univ_of_forall fun k => mem_iUnion.mpr ⟨f k,rfl⟩
  rw [hu,mk_univ,mk_ord_toType] at ht
  exact lam_lt_theta.not_ge ht

theorem interval_bound {p : D} {I : Type} (hc : SparseSpectrum.ClosedBelow nu P)
    (hp : Protects P V nu) (hg : GuessTruth B L) (hcc : IU1635.CC (Pair F e) lam)
    (hw : FinalPower D nu theta) (hi : #I ≤ lam) (G : I → Diagram D)
    (hx : ∀ j, (G j).Excludes p)
    (hr : ∀ s : N → D, ∃ q : D, ⊥ < q ∧ q ≤ p ∧ ∃ j a, Recorded (G j) L q s a) :
    False := by
  obtain ⟨W,hW⟩ := separated hw
  have select (k : T) : ∃ r : D, ⊥ < r ∧ r ≤ p ∧
      ∃ j i w a, Ticket (G j) L r (W k) a i w := by
    obtain ⟨u,hu,hup,j,b,hb⟩ := hr (W k)
    obtain ⟨v,hv,hvu,l,hl⟩ := sealed_ladder hc hp hg ranks_small (search (G j) b) hu
    obtain ⟨r,hr',hrv,y,hy⟩ := pick hv (le_top.trans_eq (b (tag L l)).total.symm)
    refine ⟨r,hr',hrv.trans (hvu.trans hup),j,l,y,b,⟨?_,?_⟩,?_,hy⟩
    · exact fun t ht => hb.edge t (ht.trans (hrv.trans hvu))
    · exact fun t ht => hb.triple t (ht.trans (hrv.trans hvu))
    · exact fun ξ m hm => (inf_le_inf_right _ hrv).trans (hl ξ m hm)
  choose u hu hv j l y b hb using select
  have hsize := IU1635.prod_bound uncountable_lam.le hi (IU1635.prod_bound uncountable_lam.le
    (mk_ord_toType lam).le (mk_ord_toType lam).le)
  obtain ⟨k,m,hkm,he,hne⟩ := thinning hcc hsize (fun z => (j z,l z,y z)) u hu
  obtain ⟨hj,hly⟩ := Prod.mk.inj he
  obtain ⟨hl,hy⟩ := Prod.mk.inj hly
  have hm := hb m
  rw [← hj,← hl,← hy] at hm
  exact hne (disjoint_iff_inf_le.mpr ((collide hm (hb k) (hx (j k)) (hv m) (hv k)).trans_eq
    (hW k m hkm))).symm

end IU.Model1636.Hosts
