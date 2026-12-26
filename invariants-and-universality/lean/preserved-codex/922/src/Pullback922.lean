import Fiber922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (Projection fieldRead)

def projected (B : Set X) (P : X → X → Prop) : Set (W × X) :=
  {p | ∃ x ∈ B, proj x = p.1 ∧ P x p.2}

def bits (u : S) := u.map fun i => left i == 1

theorem bits_pr : Primrec bits :=
  Primrec.list_map Primrec.id
    (Primrec₂.mk (Primrec.beq.comp (pl.comp Primrec.snd) (Primrec.const 1)))

theorem bits_pref (x : X) (m : ℕ) :
    bits (pref x m) = TypicalConstantSelection.pref (TypicalConstantSelection.flat (proj x)) m := by
  have e : (fun i => left i == 1) ∘ x = TypicalConstantSelection.flat (proj x) := by
    funext i
    simp [TypicalConstantSelection.flat,proj,left]
  simp only [bits,pref,TypicalConstantSelection.pref,List.map_map,e]

variable {B : Set X} {P : X → X → Prop}

theorem projected_an (h : rc B) (g : an P) : Projection fieldRead (projected B P) := by
  obtain ⟨t,ht,e⟩ := an_and (d_rc h).1 g
  have r {f : ℕ → ℕ} (hf : Primrec f) :
      Primrec (fun a : (List Bool × S) × S => a.2.map f) :=
    Primrec.list_map Primrec.snd (Primrec₂.mk (hf.comp Primrec.snd))
  have c := conj (Primrec.eq.comp (bits_pr.comp (r pl))
    (Primrec.fst.comp Primrec.fst)).computablePred
    (pre ht ((r pl).pair ((Primrec.snd.comp Primrec.fst).pair (r pr))))
  refine ⟨_,c,?_⟩
  rintro ⟨w,y⟩
  have m (f z : X) (n : ℕ) :
      (TypicalConstantSelection.pref z n).map f = pref (f ∘ z) n := by
    simp only [pref,TypicalConstantSelection.pref,List.map_map]
  simp only [fieldRead,m,bits_pref]
  constructor
  · rintro ⟨x,hx,rfl,hp⟩
    obtain ⟨v,hv⟩ := (e x y).mp ⟨hx,hp⟩
    have l : left ∘ zip x v = x := by funext i; simp [left,zip]
    have k : right ∘ zip x v = v := by funext i; simp [right,zip]
    exact ⟨zip x v,fun n => by rw [l,k]; exact ⟨rfl,hv n⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨hb,hp⟩ := (e (left ∘ z) y).mpr ⟨right ∘ z,fun n => (hz n).2⟩
    refine ⟨_,hb,?_,hp⟩
    apply TypicalConstantSelection.tapes.injective
    funext i
    exact TypicalConstantSelection.pref_eq.mp (hz (i+1)).1 i (Nat.lt_succ_self i)

theorem projected_disjoint (hi : ∀ x y, (E B).r x y → P x = P y) :
    Disjoint (projected B P) (projected B (fun x y => ¬P x y)) := by
  apply Set.disjoint_left.mpr
  rintro ⟨w,y⟩ ⟨a,ha,ea,ga⟩ ⟨b,hb,eb,gb⟩
  have e : proj a = proj b := ea.trans eb.symm
  exact gb (hi a b ((on_domain ha hb).mpr (by rw [e]; exact F.refl _)) ▸ ga)

theorem projected_invariant (hs : ∀ w u, F w u → w ∈ proj '' B → u ∈ proj '' B)
    (hi : ∀ x y, (E B).r x y → P x = P y) :
    TypicalConstantSelection.FieldInvariant TypicalConstantSelection.F (projected B P) := by
  have mono (w u : W) (e : F w u) : Prod.mk w ⁻¹' projected B P ⊆
      Prod.mk u ⁻¹' projected B P := by
    rintro y ⟨x,hx,he,hp⟩
    obtain ⟨a,ha,ea⟩ := hs w u e ⟨x,hx,he⟩
    have h : F (proj x) (proj a) := by rw [show proj x = w from he,ea]; exact e
    exact ⟨a,ha,ea,hi x a ((on_domain hx ha).mpr h) ▸ hp⟩
  intro w u h
  have e := (F_window w u).mpr h
  exact Set.Subset.antisymm (mono w u e) (mono u w e.symm)

theorem measurable_holds {n : ℕ} (h : Valid n) : MeasurableSet {y | Holds n y} := by
  choose v hv using fun y => (h.unique y).exists
  obtain ⟨l,hl,hs,hp⟩ := h
  have h : Valid n := ⟨l,hl,hs,hp⟩
  have read (y : Y) : Reads l (v y) (atom y) := by
    obtain ⟨m,hm,_,g⟩ := hv y
    rw [hm.unique hl] at g
    exact reads_of g
  have step (a : ℕ) (ha : l a ≠ 0) : MeasurableSet {y | v y a = true} := by
    induction a using ((wf_iff hs).mpr hp).induction with
    | h a ih =>
      by_cases h1 : l a = 1
      · have e : {y | v y a = true} = {y | v y (child a 0) = true}ᶜ := by
          ext y
          exact (read y).neg a h1
        rw [e]
        have b : Branch (l a) 0 := .inl ⟨h1,rfl⟩
        exact (ih _ ⟨0,rfl,b⟩ ((hs.2 _ _).mpr b)).compl
      by_cases h2 : l a = 2
      · have e : {y | v y a = true} = ⋃ i, {y | v y (child a i) = true} := by
          ext y
          rw [Set.mem_iUnion]
          exact (read y).sup a h2
        rw [e]
        exact MeasurableSet.iUnion fun i => ih _ ⟨i,rfl,.inr h2⟩ ((hs.2 _ _).mpr (.inr h2))
      let d := l a - 3
      have e : {y | v y a = true} = {y | atom y d} := by
        ext y
        exact (read y).leaf a d (by unfold d; omega)
      rw [e]
      exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have e : {y | Holds n y} = {y | v y 0 = true} := by
    ext y
    exact root_iff h (hv y)
  rw [e]
  exact step _ hs.1

theorem measurable_field (h : delta P) : MeasurableSet {p : X × X | P p.1 p.2} := by
  obtain ⟨n,hn,e⟩ := field_index h
  have hm : Measurable (fun p : X × X => zip p.1 p.2) :=
    measurable_pi_iff.mpr fun i => by
      have a : Measurable (fun x : X × X => (x.1 i,x.2 i)) :=
        (((measurable_pi_apply i).comp measurable_fst).prodMk
         ((measurable_pi_apply i).comp measurable_snd))
      exact (measurable_of_countable (fun p : ℕ × ℕ => pair p.1 p.2)).comp a
  have he : {p : X × X | P p.1 p.2} =
      (fun p : X × X => zip p.1 p.2) ⁻¹' {y | Holds n y} := by
    ext p
    exact (e _ _).symm
  rw [he]
  exact hm (measurable_holds hn)

theorem measurable_selector {s : X → X} (h : delta (fun x y => s x = y)) : Measurable s := by
  have g (A : Set X) (hA : MeasurableSet A) : AnalyticSet (s ⁻¹' A) := by
    have e : s ⁻¹' A = Prod.fst '' ({p : X × X | s p.1 = p.2} ∩ Prod.snd ⁻¹' A) := by
      ext x
      constructor
      · exact fun hx => ⟨(x,s x),⟨rfl,hx⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨he,hy⟩,rfl⟩
        exact (show s x ∈ A from (show s x = y from he).symm ▸ (show y ∈ A from hy))
    rw [e]
    exact ((measurable_field h).inter (measurable_snd hA)).analyticSet.image_of_continuous
      continuous_fst
  exact fun A hA => (g A hA).measurableSet_of_compl (g _ hA.compl)

end IU922
