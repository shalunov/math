import IU13BSupportResolve

namespace IU13B1.Supports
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


def forms (l : List Formula) := noCap :: capTest :: Fragment.missing :: l

theorem caps (u : V.isTrans H) (h : Hull V H A (forms l₀))
    (p' : V.mem P A) (pow : V.mem (V.power P) A) (m : V.mem X A) :
    ∃ Y, V.mem Y A ∧ V.mem Y (V.power P) ∧ ∀ p, V.mem p P → (V.mem p Y ↔ V.mem p X) := by
  let env := push P (push X (V.env (V.power P)))
  have ev : ∀ i, V.mem (env i) A := by
    rintro (_|_|i)
    · exact p'
    · exact m
    exact pow
  have c := h.agreement noCap (by simp [forms]) env ev
  obtain ⟨D,d⟩ := V.cut P (V.env X) (fun s => V.mem (s 0) (s 1)) (by int16410)
  change ∀ p, V.mem p D ↔ V.mem p P ∧ V.mem p X at d
  have ds : V.mem D (V.power P) := (V.laws.power_spec _ _).mpr fun _ i => ((d _).mp i).1
  apply Classical.byContradiction
  intro fail
  have no : Fragment.Sat V A env noCap := by
    intro Y a₁ b₁ test
    have e := h.agreement capTest (by simp [forms]) (push Y env) (by
      rintro (_|i)
      · exact a₁
      exact ev i)
    have tt := (capped V H P X (V.power P) Y).mp (e.mp test)
    exact fail ⟨Y,a₁,b₁,fun p hp => tt p (u _ (h.inside _ p') _ hp) hp⟩
  exact c.mp no D (u _ (h.inside _ pow) _ ds) ds
    ((capped V H P X (V.power P) D).mpr fun p _ hp =>
      (d _).trans (and_iff_right hp))

theorem closed_value (u : V.isTrans H) (c : Fragment.Collapse V H A U f (forms l₀))
    (mk : V.Map b X Y) (m : V.mem b A) (xa : V.mem x A) (xx : V.mem x X) :
    V.mem (V.app b x) A := by
  have eq := c.hull.agreement Fragment.missing (by simp [forms]) (push b (V.env x))
    (by rintro (_|i); exact m; exact xa)
  rw [missing_iff,missing_iff] at eq
  by_contra no
  have b' := (mk.2 _ xx).2
  refine eq.mp ?_ _ (u _ (c.hull.inside _ m) _ b') b' ?_
  · intro z n w t
    obtain ⟨i,_,rfl⟩ := mk.1 _ w
    have r := t _ (c.pair_members n).1 ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
    have l : x = i := ((V.laws.pair_spec _ _ _).mp r).elim id id
    exact no (l.symm ▸ (c.unpack n).2)
  intro y _ hy
  rcases (V.laws.pair_spec _ _ _).mp hy with rfl|rfl <;>
    exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)

end IU13B1.Supports
