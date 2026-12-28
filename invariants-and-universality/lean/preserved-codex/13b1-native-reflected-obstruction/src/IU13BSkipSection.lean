import IU13BSkipSigned

namespace IU13B1.Skipped
open IU13B1.Hulls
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
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}


theorem fixed_column (d : Grid V π) (y : V.obj) :
    ∃ f, BorelMap V f ∧ ∀ x, V.mem x (C V) → ∀ n, V.mem n (V.app f x) ↔
      (∃ i, V.mem i x ∧ Address V π V.empty i n) ∨ ∃ i, V.mem i y ∧ Address V π V.one i n := by
  obtain ⟨T,_,m,_⟩ := d
  have bound {q i n} (v : Address V π q i n) : V.mem n V.omega :=
    (pair_domain m (address_iff.mp v)).2
  obtain ⟨_,r⟩ := V.relate (C V) (C V) (push π (push V.empty (push V.one (V.env y))))
    (fun s => ∀ n, V.mem n (s 1) ↔
      (∃ i, V.mem i (s 0) ∧ Address V (s 2) (s 3) i n) ∨
      ∃ i, V.mem i (s 5) ∧ Address V (s 2) (s 4) i n) (by unfold Address; int16410)
  change V.Rel (C V) (C V) _ (fun x u => ∀ n, V.mem n u ↔
    (∃ i, V.mem i x ∧ Address V π V.empty i n) ∨ ∃ i, V.mem i y ∧ Address V π V.one i n) at r
  obtain ⟨f,h,p⟩ := select r (by
    intro x _
    obtain ⟨v,t⟩ := V.cut V.omega (push x (push y (push π (push V.empty (V.env V.one)))))
      (fun s => (∃ i, V.mem i (s 1) ∧ Address V (s 3) (s 4) i (s 0)) ∨
        ∃ i, V.mem i (s 2) ∧ Address V (s 3) (s 5) i (s 0)) (by unfold Address; int16410)
    refine ⟨_,(V.laws.power_spec _ _).mpr (fun _ u => ((t _).mp u).1),fun n =>
      (t _).trans ⟨And.right,fun w => ⟨?_,w⟩⟩⟩
    exact w.elim (fun ⟨_,_,v⟩ => bound v) (fun ⟨_,_,v⟩ => bound v))
  refine ⟨f,borel_map ⟨h,?_⟩,p⟩
  intro n _
  obtain ⟨a,j⟩ := V.cut V.omega (push π (push V.empty (V.env n)))
    (fun s => Address V (s 1) (s 2) (s 0) (s 3)) (by unfold Address; int16410)
  have l := event_hit (V := V) (fun i => Address V π V.empty i n) ⟨a,j⟩
  have k := constant_event V (∃ i, V.mem i y ∧ Address V π V.one i n)
  refine (l.neg.imp k).agree fun x hx => Iff.trans ?_ (p x hx n).symm
  exact ⟨fun a => or_iff_not_imp_left.mpr a,fun a => or_iff_not_imp_left.mp a⟩

end IU13B1.Skipped
