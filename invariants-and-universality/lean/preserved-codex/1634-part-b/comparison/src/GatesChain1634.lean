import GatesFull1634

/-!
§16.3.4. Transfer the chain condition of the named data to the actual
legal-pair order. The smaller regular cut uses the preparation's
preservation. At the larger cut its chain condition suffices.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order Set EastonGround EastonBV EastonBV.Name IU1631 IU1632
open IU1635 (Gates Data Prep Preparation)
open DeltaCount (Stage)
universe u
local notation "P" => Prep K3 K1
local notation "D" => Data K3 K1
local notation "V" => Stage K2
local notation "B" => PosetRO P
variable {g : Gates K3.{u} K1.{u}}

namespace GateLift

variable {ρ : Cardinal.{u}}
local notation "W" => Stage (succ ρ)

/-- The projection of an event to the preparation, allowing a
possibly different piece of live iteration data at each condition. -/
def possible (a : PosetRO g.Full) : PosetRO (Prep K3.{u} K1) :=
  ⨆ t : {t : g.Full // t ∈ roSet a}, condition t.val.val.1

theorem possible_at {a : PosetRO g.Full} {t : g.Full} (ht : t ∈ roSet a) :
    condition t.val.1 ≤ possible a :=
  le_iSup_of_le (⟨t,ht⟩ : {t : g.Full // t ∈ roSet a}) le_rfl

/-- A common live extension of two pieces of data realizes an actual
common condition once both earlier components hold on the same piece. -/
theorem joint {a b : g.Full} {w : D} {p : P}
    (ha : w ≤ a.val.2) (hb : w ≤ b.val.2)
    (h₁ : condition p ≤ condition a.val.1)
    (h₂ : condition p ≤ condition b.val.1)
    (hl : condition p ≤ g.live w) : SparseNames.Compatible a b := by
  obtain ⟨q,hq,hqa⟩ := below h₁
  obtain ⟨r,hr,hrb⟩ := below ((condition_mono hq).trans h₂)
  obtain ⟨s,hs,hw⟩ := legal_of_live ((condition_mono (hr.trans hq)).trans hl)
  exact ⟨make s w hw, ⟨hs.trans (hr.trans hqa),ha⟩, ⟨hs.trans hrb,hb⟩⟩

/-- For any antichain of full events indexed by a protected successor
at least ℵ₂, the possible indices are bounded in the preparation. -/
theorem bounded (hρ : ℵ₀ ≤ ρ) (hp : Protects (Prep K3.{u} K1) W ρ)
    (hcc : g.CC) (e : Stage K2.{u} → W) (he : StrictMono e)
    (F : W → PosetRO g.Full) (hd : ∀ x y, x ≠ y → Disjoint (F x) (F y)) :
    (⨆ b : W, (⨆ x : Ioi b, possible (F x.val))ᶜ) = ⊤ := by
  let T (x : W) := possible (F x)
  have hbot : (⨅ b : W, ⨆ x : Ioi b, T x.val) = ⊥ := by
    apply bot_unique
    intro p hp'
    have hU (b : W) : condition p ≤ ⨆ x : Ioi b, T x.val :=
      (condition_le_iff _ _).mpr ((roSet_iInf _ _).mp hp' b)
    let R (i : V) := namedIncreasingRead T (e i)
    let Pick (x : W) (d : D) := {t : g.Full // t ∈ roSet (F x) ∧ t.val.2 = d}
    let A (i : V) (d : D) := ⨆ x : W, ⨆ t : Pick x d,
      R i x ⊓ condition t.val.val.1
    have hA (i : V) : condition p ≤ ⨆ d, A i d ⊓ g.live d := by
      have base := zeroColor (hρ.trans (le_succ _))
      have hR : condition p ≤ ⨆ x, R i x := namedIncreasingRead_total hp
        (fun i => lt_succ_iff.mp (DeltaCount.stage_initial_small i)) T p base hU (e i)
      refine hR.trans (iSup_le fun x => ?_)
      have ht : R i x ≤ T x := namedIncreasingRead_le _ _ _
      rw [← inf_eq_left.mpr ht]
      unfold T possible
      rw [inf_iSup_eq]
      refine iSup_le fun t => le_iSup_of_le t.val.val.2 (le_inf ?_
        (inf_le_right.trans (live_of_legal t.val.property.2)))
      exact le_iSup_of_le x (le_iSup_of_le (⟨t.val,t.property,rfl⟩ : Pick x t.val.val.2) le_rfl)
    obtain ⟨r,_,i,j,hij,d,d',w,hdw,hdw',h⟩ := hcc A p hA
    have h₁ : condition r ≤ A i d := h.trans (inf_le_left.trans inf_le_left)
    have h₂ : condition r ≤ A j d' := h.trans (inf_le_left.trans inf_le_right)
    obtain ⟨a,ha,x,hx⟩ := condition_choose h₁
    obtain ⟨b,hb,t,ht⟩ := condition_choose hx
    obtain ⟨c,hc,y,hy⟩ := condition_choose ((condition_mono (hb.trans ha)).trans h₂)
    obtain ⟨s,hs,v,hv⟩ := condition_choose hy
    have ht' := (condition_mono (hs.trans hc)).trans ht
    have hne : x ≠ y := by
      intro hxy
      have hh := namedIncreasingRead_increasing T (he hij) hxy.ge
      exact roSet_bot s ((condition_le_iff _ _).mp
        ((le_inf (ht'.trans inf_le_left) (hv.trans inf_le_left)).trans hh.le_bot))
    have hwl : condition s ≤ g.live w :=
      (condition_mono (hs.trans (hc.trans (hb.trans ha)))).trans (h.trans inf_le_right)
    obtain ⟨z,hzt,hzv⟩ := joint (a := t.val) (b := v.val)
      (hdw.trans_eq t.property.2.symm) (hdw'.trans_eq v.property.2.symm)
      (ht'.trans inf_le_right) (hv.trans inf_le_right) hwl
    have hz : z ∈ roSet (F x ⊓ F y) :=
      ⟨(F x).val.lower hzt t.property.1,(F y).val.lower hzv v.property.1⟩
    exact (roSet_bot z ((hd x y hne).le_bot hz)).elim
  have h := congrArg (fun a : B => aᶜ) hbot
  simpa only [compl_iInf,compl_bot,T] using h


theorem embed : ∃ e : Stage K2.{u} → Stage K3.{u}, StrictMono e := by
  have h : K2.{u}.ord ≤ K3.ord := Cardinal.ord_le_ord.mpr (le_succ _)
  let e (x : Stage K2.{u}) : Stage K3.{u} :=
    Ordinal.ToType.mk ⟨x.toOrd.val,x.toOrd.property.trans_le h⟩
  refine ⟨e,fun x y hxy => ?_⟩
  exact Ordinal.ToType.mk.strictMono (show x.toOrd.val < y.toOrd.val from
    Ordinal.ToType.mk.symm.strictMono hxy)

end GateLift
open GateLift

/-- Simultaneously bound the supports of ≤ ℵ₁ many names, using a
single common preparation refinement but allowing the actual data to
depend on both parts of the generic. -/
theorem gatesMiddle (hp : Preparation K2.{u} K3 K1) (hcc : g.CC) :
    Protects g.Full V K1 := by
  intro J hJ F _ hDis
  let E (j : J) (b : V) := (⨆ x : Ioi b, possible (F j x.val))ᶜ
  have hE (j : J) : (⨆ b, E j b) = ⊤ :=
    bounded inf1 (prepMiddle hp) hcc id strictMono_id (F j) (hDis j)
  have hmono (j : J) : Monotone (E j) := by
    intro b c hbc
    exact compl_le_compl (iSup_le fun x =>
      le_iSup_of_le (⟨x.val,hbc.trans_lt x.property⟩ : Ioi b) le_rfl)
  apply bot_unique
  intro w hw
  obtain ⟨r,hr,b,hb⟩ := joint_witness_bound (prepMiddle hp) hJ E w.val.1 hE
  let u := make r w.val.2 (strengthen hr w.property.2)
  have hu : u ≤ w := ⟨hr,le_rfl⟩
  have hpos := (condition_le_iff u _).mpr ((roSet_iInf _ _).mp
    ((CofEvent F).val.lower hu hw) b)
  obtain ⟨s,hs,j,hj⟩ := condition_choose hpos
  obtain ⟨t,ht,x,hx⟩ := condition_choose hj
  have htrue := possible_at ((condition_le_iff t _).mp hx)
  have hbound : condition r ≤ E j b :=
    (hb j).trans (iSup_le fun z => hmono j z.property)
  have hfalse : condition t.val.1 ≤ (possible (F j x.val))ᶜ :=
    ((condition_mono (show t.val.1 ≤ r from ht.1.trans hs.1)).trans hbound).trans
      (compl_le_compl (le_iSup_of_le x le_rfl))
  exact (roSet_bot t.val.1 ((condition_le_iff _ _).mp
    ((le_inf htrue hfalse).trans inf_compl_eq_bot.le))).elim

/-- A purported ℵ₃-antichain would give a bounded set of possible
indices in the preparation. Its ℵ₃-cc then gives a ground bound. -/
theorem gatesCC (hp : Preparation K2.{u} K3 K1) (hcc : g.CC) :
    DeltaCount.ChainCondition K3 (@SparseNames.Compatible g.Full _) := by
  have hprep : DeltaCount.ChainCondition K3 (@SparseNames.Compatible (Prep K3.{u} K1) _) :=
    hp.2.2.1
  refine DeltaCount.cc_of_stage fun f => ?_
  by_contra! hn
  let F (x : Stage K3.{u}) := condition (f x)
  have hd (x y : Stage K3.{u}) (hne : x ≠ y) : Disjoint (F x) (F y) :=
    condition_disjoint_of_incompatible (hn x y hne)
  let E (b : Stage K3.{u}) := (⨆ x : Ioi b, possible (F x.val))ᶜ
  obtain ⟨e,he⟩ := GateLift.embed.{u}
  have he' : (⨆ b, E b) = ⊤ :=
    bounded inf2 (Protects.of_cc (isRegular_succ inf2) (lt_succ _) hprep) hcc e he F hd
  let S (p : P) := ∃ b, condition p ≤ E b
  have hs : SparseNames.DenseBelow S :=
    fun p => condition_choose (p := p) (le_top.trans he'.ge)
  obtain ⟨T,hT,hA,hm⟩ := SparseNames.exists_deciding_antichain S hs
  have hsize : #T ≤ K2 := lt_succ_iff.mp (hprep T (fun _ h _ h' => hA h h'))
  choose b hb using fun t : T => hT t t.property
  obtain ⟨z,hz⟩ := stageBound inf2 hsize b
  obtain ⟨q,hq,r,hr,hr'⟩ := hm (f z).val.1
  have htrue : condition r ≤ possible (F z) :=
    (condition_mono hr).trans (possible_at (t := f z) ((condition_le_iff _ _).mp le_rfl))
  have hfalse : condition r ≤ (possible (F z))ᶜ :=
    ((condition_mono hr').trans (hb ⟨q,hq⟩)).trans (compl_le_compl
      (le_iSup_of_le (⟨z,hz ⟨q,hq⟩⟩ : Ioi (b ⟨q,hq⟩)) le_rfl))
  exact roSet_bot r ((condition_le_iff _ _).mp ((le_inf htrue hfalse).trans inf_compl_eq_bot.le))


theorem gatesProtects (hp : Preparation K2.{u} K3 K1) (hc : g.Closed) (hcc : g.CC)
    {ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hρψ : ρ < ψ) :
    Protects g.Full (Stage ψ) ρ := by
  rcases le_or_gt ψ K1 with h | h
  · exact Protects.of_closedBelow hψ hρψ (hρψ.trans_le h) (gatesClosed hp hc)
  rcases (succ_le_of_lt h).eq_or_lt with he | he
  · subst ψ
    exact (gatesMiddle hp hcc).mono (lt_succ_iff.mp hρψ)
  · exact Protects.of_cc hψ hρψ (SparseNames.cc_mono (gatesCC hp hcc) (succ_le_of_lt he))

/-- Rule out every named collapse, even where its domain is a
variable ordinal below the proposed cardinal. -/
theorem gatesPreserved (hp : Preparation K2.{u} K3 K1) (hc : g.Closed) (hcc : g.CC)
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (cardinalCollapseTruth κ : PosetRO g.Full) = ⊥ := by
  let A : Name (PosetRO g.Full) := check (ordPreset κ.ord)
  apply bot_unique
  refine iSup_le fun J => ?_
  rw [checkedRoster_mem, iSup_inf_eq]
  refine iSup_le fun i => ?_
  let d := i.toOrd.val
  rw [inf_iSup_eq]
  refine iSup_le fun G => ?_
  have hf := functionalGraph_domain_congr A G J (check (ordPreset d))
  have hv := coversGraph_domain_congr A G J (check (ordPreset d))
  have h := noInfiniteCardinalCollapse_of_regularCofinalGraph
    («P» := g.Full) (fun hψ hρψ => gatesProtects hp hc hcc hψ hρψ) hκ i.toOrd.property G
  exact (le_inf ((inf_le_inf_left _ inf_le_left).trans hf)
    ((inf_le_inf_left _ inf_le_right).trans hv)).trans h.le

structure GatesFacts (g : Gates K3.{u} K1) : Prop where
  ne : Nonempty g.Full
  size : #g.Full = K3
  dense : ∃ S : Set g.Full, #S ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ S)
  closed : SparseSpectrum.ClosedBelow K1 g.Full
  cc : DeltaCount.ChainCondition K3 (@SparseNames.Compatible g.Full _)
  preserved : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → (cardinalCollapseTruth κ : PosetRO g.Full) = ⊥

theorem gatesFacts (hp : Preparation K2.{u} K3 K1) (hs : g.Size)
    (hc : g.Closed) (hcc : g.CC) : GatesFacts g :=
  ⟨gatesNonempty hp hs, gatesSize hp hs, gatesDense hp hs, gatesClosed hp hc,
    gatesCC hp hcc, gatesPreserved hp hc hcc⟩

end IU1634
end

#print axioms IU1634.gatesMiddle
#print axioms IU1634.gatesCC
#print axioms IU1634.gatesPreserved
#print axioms IU1634.gatesFacts
