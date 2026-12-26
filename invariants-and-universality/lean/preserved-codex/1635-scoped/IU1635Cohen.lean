import IU1635Preservation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 150000
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

open IU1637Cohen (Cond dom mem_dom compatible_of_agree)
variable {P X : Type u} [Preorder P]
local notation "V" => Stage (succ ν)
local notation "B" => PosetRO P
local notation "C" => Cond ℵ₀ X

def Often (a : V → C → B) (p : P) (D : C → Prop) : Prop :=
  ∀ q ≤ p, ∀ i : V, ∃ r ≤ q, ∃ j > i, ∃ g : C, D g ∧ condition r ≤ a j g

/-- A partition into at most ν pieces cannot make all pieces bounded
locally. The bound here is a simultaneous bound in the prep algebra. -/
theorem often_split {a : V → C → B} {p : P} {D : C → Prop}
    (hp : Protects P V ν) (h : Often a p D) {J : Type u} (hj : #J ≤ ν)
    (d : J → C → Prop) (cover : ∀ r ≤ p, ∀ i, ∀ g, D g → condition r ≤ a i g → ∃ j, d j g) :
    ∃ r ≤ p, ∃ j, Often a r (d j) := by
  classical
  by_contra! hn
  let E (j : J) (b : V) : B :=
    ⨅ i : Ioi b, ⨅ g : {g // d j g}, (a i.val g.val)ᶜ
  have full (j : J) : (⨆ b, E j b ⊔ (condition p)ᶜ) = ⊤ := by
    apply eq_top_of_all_roSet
    intro q
    apply (roSet_iSup _ _).2
    intro r _
    by_cases hh : SparseNames.Compatible p r
    · obtain ⟨s,hsp,hsr⟩ := hh
      have no := hn s hsp j
      unfold Often at no
      push Not at no
      obtain ⟨v,hv,b,hb⟩ := no
      refine ⟨v,hv.trans hsr,b,(condition_le_iff _ _).1 (le_sup_of_le_left ?_)⟩
      apply le_iInf
      intro i
      apply le_iInf
      intro g
      rw [condition_le_iff]
      exact (lower_mem_hnot _ _).2 fun w hw he =>
        hb w hw i.val i.property g.val g.property ((condition_le_iff _ _).2 he)
    · let b : V := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr (zero_le.trans_lt (lt_succ ν))⟩
      exact ⟨r,le_rfl,b,(condition_le_iff _ _).1 (le_sup_of_le_right
        (le_compl_iff_disjoint_right.2 (condition_disjoint_of_incompatible hh).symm))⟩
  obtain ⟨q,hq,b,hb⟩ := joint_witness_bound hp hj (fun j b => E j b ⊔ (condition p)ᶜ) p full
  obtain ⟨r,hr,i,hi,g,hg,ha⟩ := h q hq b
  obtain ⟨j,hd⟩ := cover r (hr.trans hq) i g hg ha
  obtain ⟨s,hs,k,hk⟩ := condition_choose ((condition_mono hr).trans (hb j))
  have hE : condition s ≤ E j k.val := by
    have hsp := condition_mono (hs.trans (hr.trans hq))
    exact (le_inf hk hsp).trans (by rw [inf_comm, inf_sup_left,inf_compl_eq_bot,sup_bot_eq]; exact inf_le_right)
  simp only [E, le_iInf_iff] at hE
  have he : condition s ≤ (a i g)ᶜ :=
    hE ⟨i,k.property.trans_lt hi⟩ ⟨g,hd⟩
  exact roSet_bot s ((condition_le_iff _ _).1 ((le_inf ((condition_mono hs).trans ha) he).trans_eq inf_compl_eq_bot))

theorem cohen_named_pair (hν : ℵ₀ ≤ ν) (hp : Protects P V ν) : NamedComparablePair P V C := by
  classical
  intro a p ha _
  let : NoMaxOrder V := Cardinal.noMaxOrder (hν.trans (le_succ ν))
  have ho : Often a p (fun _ => True) := by
    intro q hq i
    obtain ⟨j,hj⟩ := exists_gt i
    obtain ⟨r,hr,g,hg⟩ := condition_choose ((condition_mono hq).trans (ha j))
    exact ⟨r,hr,j,hj,g,trivial,hg⟩
  have hnat : #(ULift.{u} ℕ) ≤ ν := by rw [mk_uLift,mk_nat,lift_aleph0]; exact hν
  obtain ⟨q,hq,k,hk⟩ := often_split hp ho hnat
    (fun n g => #(dom g) = n.down) (fun _ _ _ g _ _ => by
      obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp g.small
      exact ⟨⟨n⟩,hn⟩)
  by_contra! hn
  have descend (n : ℕ) (r : P) (hr : r ≤ p) (D : C → Prop) (hd : Often a r D)
      (s : Set X) (sz : ∀ g, D g → #(dom g \ s : Set X) ≤ n)
      (agree : ∀ g, D g → ∀ f, D f → ∀ x ∈ s, ∀ b c, (x,b) ∈ g.graph → (x,c) ∈ f.graph → b = c) :
      False := by
    induction n using Nat.strong_induction_on generalizing r D s with
    | h n ih =>
      obtain ⟨v,hv,i,_,g,hg,hA⟩ := hd r le_rfl
        (Classical.choice (stage_nonempty_of_regular (isRegular_succ hν)))
      let J := (↥(dom g \ s : Set X)) × ULift.{u} Bool
      have hj : #J ≤ ν := prod_bound hν
        ((mk_le_mk_of_subset sdiff_subset).trans (g.small.le.trans hν))
        ((Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le.trans hν)
      let d (j : J) (f : C) := D f ∧ (j.1.val,j.2.down) ∈ f.graph
      have hv' : Often a v D := fun w hw => hd w (hw.trans hv)
      let E (f : C) := D f ∧ ∃ j, d j f
      have he : Often a v E := by
        intro w hw k'
        obtain ⟨u,hu,l,hl,f,hf,hF⟩ := hv' w hw (max k' i)
        refine ⟨u,hu,l,(le_max_left _ _).trans_lt hl,f,⟨hf,?_⟩,hF⟩
        by_contra hno
        apply hn u (hu.trans (hw.trans (hv.trans hr))) i l ((le_max_right _ _).trans_lt hl) g f _
          (le_inf ((condition_mono (hu.trans hw)).trans hA) hF)
        apply compatible_of_agree le_rfl
        intro x b c hb hc
        by_cases hx : x ∈ s
        · exact agree _ hg _ hf x hx _ _ hb hc
        · exact (hno ⟨(⟨x,mem_dom.mpr ⟨b,hb⟩,hx⟩,⟨c⟩),hf,hc⟩).elim
      obtain ⟨w,hw,j,hw'⟩ := often_split hp he hj d (fun _ _ _ _ hf _ => hf.2)
      have drop (f : C) (hf : d j f) : #(dom f \ insert j.1.val s : Set X) < ↑n := by
        let L := dom f \ insert j.1.val s
        have hm : j.1.val ∉ L := fun h' => h'.2 (mem_insert _ _)
        have hs : insert j.1.val L ⊆ dom f \ s := by
          rintro x (hx|hx)
          · subst x
            exact ⟨mem_dom.mpr ⟨_,hf.2⟩,j.1.property.2⟩
          · exact ⟨hx.1,fun h' => hx.2 (mem_insert_of_mem _ h')⟩
        have hl : #L + 1 ≤ ↑n := (mk_insert hm).symm.trans_le ((mk_le_mk_of_subset hs).trans (sz f hf.1))
        obtain ⟨m,hm'⟩ := Cardinal.lt_aleph0.mp
          ((mk_le_mk_of_subset (show L ⊆ dom f from sdiff_subset)).trans_lt f.small)
        change #L < _
        rw [hm'] at hl ⊢
        exact Cardinal.natCast_add_one_le_iff.mp hl
      obtain ⟨_,_,_,_,f,hf,_⟩ := hw' w le_rfl i
      have hpos : 0 < n := by
        have hn' : (0 : Cardinal.{u}) < n := zero_le.trans_lt (drop f hf)
        exact_mod_cast hn'
      refine ih (n-1) (Nat.sub_lt hpos Nat.zero_lt_one) w (hw.trans (hv.trans hr)) _ hw'
        (insert j.1.val s) ?_ ?_
      · intro z hz
        obtain ⟨m,hm⟩ := Cardinal.lt_aleph0.mp
          ((mk_le_mk_of_subset (show dom z \ insert j.1.val s ⊆ dom z from sdiff_subset)).trans_lt z.small)
        have h' := drop z hz
        rw [hm] at h' ⊢
        have hj' : m < n := by exact_mod_cast h'
        exact_mod_cast Nat.le_sub_one_of_lt hj'
      · intro z hz l hl x hx b c hb hc
        rcases hx with hx|hx
        · subst x
          exact (z.functional hb hz.2).trans (l.functional hc hl.2).symm
        · exact agree _ hz.1 _ hl.1 _ hx _ _ hb hc
  exact descend k.down q hq _ hk ∅ (fun g hg => by rw [sdiff_empty]; exact le_of_eq hg)
    (fun _ _ _ _ _ hx => hx.elim)

end IU1635
