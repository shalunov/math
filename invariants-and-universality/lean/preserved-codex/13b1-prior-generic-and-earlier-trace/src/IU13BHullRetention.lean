import IU13BHullProjection

namespace IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}


theorem retains (h : Collapse V H₁ A₁ U₁ f₁ l₁) (c : Count V U) (o : V.isTrans U)
    (s : V.sub U A₁) : ∀ x, V.mem x U → V.app f₁ x = x := by
  obtain ⟨B,b⟩ := V.cut U (V.env f₁)
    (fun e => ¬ V.atPair (e 1) (e 0) (e 0)) (by int16410)
  have eq (x) (i : V.mem x U) : V.mem x B ↔ V.app f₁ x ≠ x := by
    rw [b]
    refine ⟨fun n k => n.2 ?_,fun n => ⟨i,fun a => n (map_at h.maps.1 a)⟩⟩
    have v := (h.maps.1.2 _ (s _ i)).2
    rw [k] at v
    exact v
  intro x i
  by_contra n
  obtain ⟨y,u,m⟩ := V.laws.foundation B (nonempty_set ((eq x i).mpr n))
  have j := ((b _).mp u).1
  have sub := o _ j
  apply (eq _ j).mp u
  refine h.fixed (s _ j) (ZFCModel.trans (sub_bound sub) c) ?_
  intro z k _
  exact Classical.byContradiction fun v => m _ k ((eq _ (sub _ k)).mpr v)

theorem retained_map (h : Collapse V H₁ A₁ U₁ f₁ l₁) (c : Count V U) (o : V.isTrans U)
    (s : V.sub U A₁) (m : V.mem U A₁) (f₀ : V.Map f A U) (a₀ : V.mem f A₁)
    (a₁ : V.sub A A₁) :
    V.app f₁ U = U ∧ ∀ x, V.mem x A →
      V.atPair (V.app f₁ f) (V.app f₁ x) (V.app f x) ∧
      V.app (V.app f₁ f) (V.app f₁ x) = V.app f x := by
  have z := retains h c o s
  refine ⟨h.fixed m c (fun _ i _ => z _ i),?_⟩
  intro x i
  obtain ⟨b,j⟩ := f₀.2 _ i
  have w := (h.graph_entry a₀ (a₁ _ i) (s _ b)).mpr j
  rw [z _ b] at w
  refine ⟨w,V.laws.application _ _ _ w ?_⟩
  intro y e
  obtain ⟨u,v,t,d⟩ := (h.graph.image a₀).mp e
  obtain ⟨k,p,rfl⟩ := f₀.1 _ t
  rw [h.ordered v,z _ (f₀.2 _ p).1] at d
  obtain ⟨p₁,p₂⟩ := ordered_inj (M := V) d
  obtain rfl := h.injective _ _ (a₁ _ p) (a₁ _ i) p₁
  exact p₂.symm

end IU13B1.Hulls
