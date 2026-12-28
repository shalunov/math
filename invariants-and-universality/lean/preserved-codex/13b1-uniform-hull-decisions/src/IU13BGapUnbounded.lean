import IU13BGapSize

namespace IU13B1.Gap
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


theorem successor_above (o : V.Ordinal d) (x₀ : V.mem x d) (y₀ : V.mem y d)
    (l : V.mem x y) : V.succ x = y ∨ V.mem (V.succ x) y := by
  have s : V.sub (V.succ x) y := by
    intro a e
    rcases (V.mem_succ _ _).mp e with u|rfl
    · exact o.2.1 _ y₀ _ l _ u
    exact l
  rcases ord_compare (Large.next_ordinal (ord_mem o x₀)) (ord_mem o y₀) with k|k
  · exact .inl (V.laws.ext _ _ fun _ => ⟨s _,k _⟩)
  exact .inr k

theorem no_last (cf : V.Cofinality V.omegaOne d) (dd : V.mem d V.omegaTwo) :
    NoLast V d := by
  intro x e
  have o := ord_mem V.laws.omegaTwo_spec.1.1 dd
  obtain ⟨b,m,l⟩ := bounded_cf cf o (fun y h => by
    have v := ((V.laws.pair_spec _ _ _).mp h).elim id id
    exact v.symm ▸ e) (Cross.single_count V x)
  have k := l x ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  rcases successor_above o e m k with u|u
  · exact u.symm ▸ m
  exact o.1 _ m _ u

theorem lift_limit (e : Inclusion V V') (u : NoLast V d) : NoLast V' (e.j d) := by
  intro x m
  obtain ⟨y,h,rfl⟩ := (e.members _ _).mp m
  rw [← e.succ]
  exact (e.mem _ _).mpr (u _ h)

end IU13B1.Gap
