import RelativeTest922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

open Compact (paths represents)
open TypicalConstantSelection (Tree Duo Rules Allowed Viable InTree RankIndex)

open TypicalConstantSelection (Next rules_exist rules_unique safe_allowed avoid_complement
  bit_encoding both_viable viable_mem next_least safe_bounds keep_realized next_wf)
variable {U V : X → Tree} {P : X → X → Prop}

theorem pruned_code (ht : regular U) (hv : regular V) {x : X} {a : Duo}
    (wf : WellFounded (Next (U x) (V x) a.1 a.2))
    {R : RankIndex → Prop} (r : Rules (U x) (V x) a.1 a.2 R) :
    RelTree x (Viable (Allowed R)) := by
  have aux (Z : (RankIndex → Prop) → S → Prop)
      (h : TypicalConstantSelection.Cert (fun b => Z (TypicalConstantSelection.bit b))) :
      ∃ p, A p ∧ ∀ s, p x s ↔ Z R s := by
    let test := fun u s => ∃ b, states U V u a (TypicalConstantSelection.bit b) ∧
      Z (TypicalConstantSelection.bit b) s
    have g : A test := by
      unfold test
      apply A.witness
      have f := (tape_fn 0).map pl.to_comp
      have hr : Ar (fun w => TypicalConstantSelection.bit (right ∘ data w)) :=
        (((tape_fn 0).map pr.to_comp).sub Computable.encode).eq (.lift (const 0))
      apply A.and
      · exact A.ar ((Compact.rulesAr (ht _ f) (hv _ f) hr).sub (const a))
      exact (A.cert h).pull (f := fun z _ => right ∘ z) (i := fun _ s => s)
        (((tape_fn 0).map pr.to_comp).sub snd) (.lift Computable.id)
    refine ⟨test,g,fun s => ?_⟩
    constructor
    · rintro ⟨_,p,q⟩
      rw [rules_unique wf p r] at q
      exact q
    intro k
    obtain ⟨y,e⟩ := bit_encoding R
    exact ⟨y,by rw [e]; exact ⟨r,k⟩⟩
  obtain ⟨p,hp,ep⟩ := aux (fun z => Viable (Allowed z)) (both_viable Primrec.id).1
  obtain ⟨q,hq,eq⟩ := aux (fun z s => ¬Viable (Allowed z) s) (both_viable Primrec.id).2
  exact rel_of_tests hp hq ep eq

theorem pruned_witness (ht : regular U) (hv : regular V) {x y : X} {D : Set X}
    (he : represents (V x) Dᶜ) {a : Duo}
    (wf : WellFounded (Next (U x) (V x) a.1 a.2))
    (m : y ∈ Compact.window (U x) a) : roof x D y := by
  obtain ⟨R,r⟩ := rules_exist wf
  have h := safe_allowed wf r
  refine ⟨_,pruned_code ht hv wf r,⟨?_,?_⟩,?_,?_,?_⟩
  · intro t p j n
    obtain ⟨u,l,g,f⟩ := p n
    exact ⟨u,(List.take_prefix _ _).trans l,g,f⟩
  · intro t p
    obtain ⟨j,g⟩ := next_least h p
    exact ⟨j,g.1⟩
  · intro k
    obtain ⟨m,l⟩ := safe_bounds h k
    exact ⟨m,fun t e p => l _ e (viable_mem p)⟩
  · exact fun _ l => avoid_complement he h fun i => viable_mem (l i)
  intro n i
  refine ⟨pref y (max n i),List.prefix_iff_eq_take.mpr ?_,?_,?_⟩
  · rw [len,take y (le_max_left _ _)]
  · rw [len]; exact le_max_right _ _
  intro j l
  rw [take y (by rwa [len] at l)]
  obtain ⟨w,p,f,g⟩ := m
  exact keep_realized wf r ⟨y,w,p,f,g,by simp [pref,TypicalConstantSelection.pref]⟩

theorem covers_compact (h : delta P) (x : X) (hk : IsSigmaCompact {y | P x y}) :
    ∀ y, P x y → roof x {z | P x z} y := by
  obtain ⟨U,ht,e⟩ := section_tree (an_and h.1 (no_roof h.2))
  obtain ⟨V,hv,f⟩ := section_tree h.2
  intro y hy
  by_contra g
  obtain ⟨w,hw⟩ := (e x y).mp ⟨hy,g⟩
  obtain ⟨p,hp,n,s⟩ := Compact.small_window hk (f x) (T := U x)
    (fun p a => ((e x _).mpr ⟨p.2,a⟩).1) ⟨(y,w),hw⟩
  apply ((e x _).mpr ⟨p.2,hp⟩).2
  exact pruned_witness ht hv (f x) (a := (pref p.1 n,pref p.2 n)) (next_wf s)
    ⟨p.2,hp,by rw [len],by rw [len]⟩

theorem sigma_of_cover {x : X} {D : Set X} (h : ∀ y ∈ D, roof x D y) :
    IsSigmaCompact D := by
  classical
  obtain ⟨c⟩ := catalogue
  let L := fun i => paths (c.tree x i)
  let F := fun i => if IsCompact (L i) ∧ L i ⊆ D then L i else ∅
  have sub (i) : IsCompact (F i) ∧ F i ⊆ D := by
    unfold F
    split
    · assumption
    exact ⟨isCompact_empty,Set.empty_subset _⟩
  refine ⟨F,fun i => (sub i).1,Set.Subset.antisymm (Set.iUnion_subset fun i => (sub i).2) ?_⟩
  intro y hy
  obtain ⟨B,hb,_,b,g,t⟩ := h y hy
  obtain ⟨i,_,e⟩ := c.full _ _ hb
  change c.tree x i = B at e
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  unfold F L
  rw [e,ite_eq_left (show IsCompact (paths B) ∧ paths B ⊆ D from ⟨bounded_compact b,g⟩)]
  exact t

theorem relative_compact_test (h : delta P) (x : X) :
    {y | P x y}.Nonempty ∧ IsSigmaCompact {y | P x y} ↔
      (∃ B, RelTree x B ∧ Trim B ∧ Bounded B ∧ (paths B).Nonempty ∧ paths B ⊆ {y | P x y}) ∧
      ∀ y, P x y → roof x {z | P x z} y := by
  constructor
  · rintro ⟨⟨y,hy⟩,g⟩
    have u := covers_compact h x g
    obtain ⟨B,e,t,b,z,p⟩ := u y hy
    exact ⟨⟨B,e,t,b,⟨y,p⟩,z⟩,u⟩
  rintro ⟨⟨_,_,_,_,⟨y,hy⟩,g⟩,u⟩
  exact ⟨⟨y,g hy⟩,sigma_of_cover u⟩

end
end RealTests
end IU922
