import BNames

/-! A measurable countable partition of a parameter space suffices to
represent a word by an expansion with fixed local word on each piece. -/
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks
open _root_.Blocks.Names Cardinal
variable {T : Set Law} {X : Type} [MeasurableSpace X] {m l : ℕ}

def Charted (f : X → F T ℵ₀ Labels) : Prop :=
  ∃ (I : Type) (_ : Countable I) (t : X → I), (∀ i, MeasurableSet {x | t x = i}) ∧
    ∀ i, ∃ (m : ℕ) (a : Local T ℵ₀ m) (v : X → Fin m → Labels),
      Measurable v ∧ ∀ x, t x = i → f x = expand T ℵ₀ (v x) a

namespace Charted

theorem labels (e : ℝ ≃ᵐ Labels) {u : X → Tuple m} (hu : Measurable u) :
    Measurable (fun x => e ∘ u x) :=
  Measurable.of_eval fun i => e.measurable.comp ((measurable_pi_apply i).comp hu)

theorem fixed (e : ℝ ≃ᵐ Labels) (a : Local T ℵ₀ m) {u : X → Tuple m} (hu : Measurable u) :
    Charted (fun x => expand T ℵ₀ (e ∘ u x) a) :=
  ⟨Unit,inferInstance,fun _ => (),by simp,fun _ => ⟨m,a,_,labels e hu,fun _ _ => rfl⟩⟩

theorem raw (e : ℝ ≃ᵐ Labels) (w : ∀ j, ℕ → Local T ℵ₀ j)
    {u : X → RawName} (hu : Measurable u) :
    Charted (fun x => expand T ℵ₀ (e ∘ cut (u x).1.1 (u x)) (w (u x).1.1 (u x).1.2)) := by
  refine ⟨ℕ × ℕ,inferInstance,fun x => (u x).1,fun i => hu.fst (measurableSet_singleton i),?_⟩
  intro i
  refine ⟨i.1,w i.1 i.2,_,labels e ((cut_meas i.1).comp hu),fun x h => ?_⟩
  change (u x).1 = i at h
  subst i
  rfl

variable {f g : X → F T ℵ₀ Labels}

theorem inv (hf : Charted f) : Charted (fun x => (f x)⁻¹) := by
  obtain ⟨I,ci,t,mt,r⟩ := hf
  refine ⟨I,ci,t,mt,fun i => ?_⟩
  obtain ⟨k,a,v,mv,he⟩ := r i
  exact ⟨k,a⁻¹,v,mv,fun x h => by simp only [he _ h,map_inv]⟩

theorem mul (hf : Charted f) (hg : Charted g) : Charted (fun x => f x * g x) := by
  obtain ⟨I,ci,t,mt,r⟩ := hf
  obtain ⟨J,cj,s,ms,q⟩ := hg
  refine ⟨I × J,inferInstance,fun x => (t x,s x),?_,?_⟩
  · rintro ⟨i,j⟩
    simp only [Prod.mk.injEq]
    exact (mt i).inter (ms j)
  rintro ⟨i,j⟩
  obtain ⟨a,u,v,mv,hu⟩ := r i
  obtain ⟨b,z,w,mw,hz⟩ := q j
  let h : X → Fin (a+b) → Labels := fun x => Fin.append (v x) (w x)
  have mh : Measurable h := by
    apply Measurable.of_eval
    intro k
    unfold h
    cases k using Fin.addCases with
    | left l => simp only [Fin.append_left]; exact (measurable_pi_apply l).comp mv
    | right l => simp only [Fin.append_right]; exact (measurable_pi_apply l).comp mw
  refine ⟨a+b,expand T ℵ₀ (Fin.castAdd b) u * expand T ℵ₀ (Fin.natAdd a) z,h,mh,?_⟩
  intro x hx
  change f x * g x = _
  rw [hu _ (congrArg Prod.fst hx),hz _ (congrArg Prod.snd hx),map_mul,
    expand_comp,expand_comp,
    show h x ∘ Fin.castAdd b = v x from funext (Fin.append_left (v x) (w x)),
    show h x ∘ Fin.natAdd a = w x from funext (Fin.append_right (v x) (w x))]

theorem test (hf : Charted f) (R : X → F T ℵ₀ Labels → Prop)
    (h : ∀ {j} (a : Local T ℵ₀ j) (v : X → Fin j → Labels), Measurable v →
      MeasurableSet {x | R x (expand T ℵ₀ (v x) a)}) : MeasurableSet {x | R x (f x)} := by
  obtain ⟨I,ci,t,mt,r⟩ := hf
  choose l a v mv eq using r
  have z : {x | R x (f x)} = ⋃ i, {x | t x = i} ∩ {x | R x (expand T ℵ₀ (v i x) (a i))} := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨t x,rfl,(eq _ x rfl) ▸ hx⟩,
      by rintro ⟨i,hi,hr⟩; rw [eq i x hi]; exact hr⟩
  rw [z]
  exact MeasurableSet.iUnion fun i => (mt i).inter (h (a i) (v i) (mv i))

end Charted
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
