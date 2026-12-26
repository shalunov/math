import Mathlib.Data.Finset.Max
import History1645

/-! Simultaneously realize finitely many requirements. Eliminate one
label of maximal height, conjoining all the requirements containing it
before projecting. This preserves consistency even when different
guests have the same history on an initial segment. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.History
open Set Cardinal IU1631 IU1632 Demand
open scoped Classical
universe u
variable {B R I X D : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}
  {A : R → (I → X) → Prop} {e : Eval B D} (h : HistoryMap A e a κ) (U : Ultra B)

def good (s : Finset (Label a κ)) :=
  ∀ F : Finset (Demand A D a), (∀ r ∈ F, inside h r s) →
    (∀ r ∈ F, U.holds (e.run (event r))) →
      ∃ w, ∀ r ∈ F, result h r w

theorem initial [Nonempty X] : good h U ∅ := by
  intro F hf hu
  have hu' := holds_fin e U F event hu
  obtain ⟨d,hd⟩ : ∃ d, ∀ r ∈ F, d ∈ event r := by
    by_contra hn
    apply (U.neg _).mp _ hu'
    rw [e.neg]
    exact U.up (e.total.ge.trans (e.mono fun d _ hd => hn ⟨d,hd⟩)) U.top
  refine ⟨fun _ => Classical.arbitrary X, fun r hr => ?_⟩
  unfold result
  have he : (fun i : ↥r.2.1 => Classical.arbitrary X) = fun i => r.1 d i.val := by
    funext i
    exact (Finset.notMem_empty _ (hf r hr i.val i.property)).elim
  rw [he]
  exact hd r hr

theorem step {s : Finset (Label a κ)} (l : Label a κ)
    (hm : ∀ z ∈ s, z.1 ≤ l.1) (ih : good h U (s.erase l)) : good h U s := by
  intro F hf hu
  let C := F.filter (fun r => uses h r l)
  let N := F.filter (fun r => ¬uses h r l)
  have hn (r) (hr : r ∈ N) : inside h r (s.erase l) := by
    obtain ⟨hr',hne⟩ := Finset.mem_filter.mp hr
    exact fun i hi => Finset.mem_erase.mpr ⟨fun e' => hne ⟨i,hi,e'⟩,hf r hr' i hi⟩
  by_cases hc : C.Nonempty
  · obtain ⟨r0,hr0⟩ := hc
    obtain ⟨i0,_,hi0⟩ := (Finset.mem_filter.mp hr0).2
    let x := r0.1
    have hx : h.tag x l.1 = l := by
      have he : l.1 = i0 := (congrArg Prod.fst hi0.symm).trans (h.height _ _)
      rw [he]; exact hi0
    have act (r) (hr : r ∈ C) := Demand.copy h r hm hx
      (hf r (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2
    let t := (s.image Prod.fst).filter (fun i => h.tag x i ∈ s.erase l)
    let k (r : Demand A D a) (i : ↥r.2.1) : Option (↥t) :=
      if g : i.val ∈ t then some ⟨i.val,g⟩ else none
    let P (r : Demand A D a) := pull (k r) r.2.2.val
    let Q : Pr (Option (↥t)) X := fun z => ∀ r ∈ C, P r z
    have hQ : Q ∈ Language A (Option (↥t)) :=
      Language.fin C P (fun r _ => Language.subst r.2.2.property (k r))
    let b : Demand A D a := ⟨x,t,project Q,Language.proj hQ⟩
    have miss (r) (hr : r ∈ C) (i : ↥r.2.1) (g : i.val ∉ t) :
        h.tag r.1 i.val = l := by
      have h1 := hf r (Finset.mem_filter.mp hr).1 _ i.property
      by_contra hn'
      exact g (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,h1,h.height _ _⟩,
        (act r hr).1 _ i.property ▸ Finset.mem_erase.mpr ⟨hn',h1⟩⟩)
    have hb : U.holds (e.run (event b)) := by
      let W (r : Demand A D a) := {d | r.2.2.val fun j => x d j.val}
      have hw (r) (hr : r ∈ C) : U.holds (e.run (W r)) :=
        (act r hr).2 ▸ hu r (Finset.mem_filter.mp hr).1
      refine U.up (e.mono ?_) (holds_fin e U C W hw)
      intro d hd
      refine ⟨x d l.1,fun r hr => ?_⟩
      have he : (more (fun j : ↥t => x d j.val) (x d l.1)) ∘ k r =
          fun i => x d i.val := by
        funext i
        simp only [Function.comp_apply,k]
        split
        · rfl
        · rename_i g
          have ee : l.1 = i.val := (congrArg Prod.fst (miss r hr i g).symm).trans (h.height _ _)
          exact congrArg (x d) ee
      change r.2.2.val (more (fun j : ↥t => x d j.val) (x d l.1) ∘ k r)
      rw [he]
      exact hd r hr
    obtain ⟨w,hw⟩ := ih (insert b N)
      (by rw [Finset.forall_mem_insert]; exact ⟨fun i hi => (Finset.mem_filter.mp hi).2,hn⟩)
      (by rw [Finset.forall_mem_insert]; exact ⟨hb,fun r hr => hu _ (Finset.mem_filter.mp hr).1⟩)
    obtain ⟨y,hy⟩ := hw b (Finset.mem_insert_self _ _)
    let w' := Function.update w l y
    refine ⟨w',fun r hr => ?_⟩
    by_cases g : uses h r l
    · have hr' : r ∈ C := Finset.mem_filter.mpr ⟨hr,g⟩
      have he : (fun i : ↥r.2.1 => w' (h.tag r.1 i.val)) =
          more (fun j : ↥t => w (h.tag x j.val)) y ∘ k r := by
        funext i
        simp only [Function.comp_apply,k]
        split
        · rename_i ht
          have he := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).2).1
          unfold w'
          rw [← (act r hr').1 _ i.property,Function.update_of_ne he]
          rfl
        · rename_i ht
          simp [w',miss r hr' i ht,more]
      unfold result
      rw [he]
      exact hy r hr'
    · have hr' : r ∈ N := Finset.mem_filter.mpr ⟨hr,g⟩
      have he : (fun i : ↥r.2.1 => w' (h.tag r.1 i.val)) =
          fun i => w (h.tag r.1 i.val) := by
        funext i
        exact Function.update_of_ne (Finset.mem_erase.mp (hn r hr' _ i.property)).1 _ _
      unfold result
      rw [he]
      exact hw r (Finset.mem_insert_of_mem hr')
  · apply ih F _ hu
    intro r hr
    exact hn r (Finset.mem_filter.mpr ⟨hr,fun g => hc ⟨r,Finset.mem_filter.mpr ⟨hr,g⟩⟩⟩)

theorem finite [Nonempty X] (s : Finset (Label a κ)) : good h U s := by
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hs : s.Nonempty
  · obtain ⟨l,hl,hm⟩ := s.exists_max_image Prod.fst hs
    exact step h U l hm (ih _ (Finset.erase_ssubset hl))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact initial h U

theorem realize [Nonempty X] :
    ∃ v : Eval B (Label a κ → X), ∀ r : Demand A D a,
      e.run (event r) ≤ v.run {w | result h r w} := by
  apply Eval.extend
  intro V F hu
  let s := F.biUnion (fun r => r.2.1.image (h.tag r.1))
  exact finite h V s F (fun r hr i hi => Finset.mem_biUnion.mpr
    ⟨r,hr,Finset.mem_image_of_mem _ hi⟩) hu

end IU1645.History
end
#print axioms IU1645.History.realize
