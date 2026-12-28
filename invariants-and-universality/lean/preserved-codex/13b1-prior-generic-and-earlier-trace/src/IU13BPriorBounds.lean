import IU13BPriorFulfil

namespace IU13B1.Prior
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


theorem assured [Countable V.obj] (M : Presentation Ω) (H F : V.obj)
    (hp : Ω.valid p) : ∃ Y, ∀ x y n, ∃ w, V.mem w Y ∧ Assured V M.edges p H F x y n w := by
  obtain ⟨K,b'⟩ := V.cut M.carrier (push M.edges (V.env p))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  have c : Cone Ω p K := fun x => (b' x).trans ⟨fun r => (M.edge _ _).mp r.2,
    fun r => ⟨(M.valid _).mpr r.1,(M.edge _ _).mpr r⟩⟩
  obtain ⟨_,_,Y,u,t',_⟩ := universe_above V (V.pair K H)
  have ky := u.transitive _ t' K ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have hy := u.transitive _ t' H ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  refine ⟨Y,?_⟩
  intro x y n
  obtain ⟨w,k⟩ := fulfil M H F x y n
  obtain ⟨v,j,h⟩ := cone_code M u hy ky c w
  refine ⟨v,j,(interpret_iff M _ _ hp).mpr ?_⟩
  apply forced_not _ _ hp
  intro G g pg
  apply (fulfils_iff M g H F x y n v).mpr
  intro z sole
  have e := k g z sole
  exact e.trans (h g pg (e ▸ sole.1)).symm

theorem Assured.value (M : Presentation Ω) (g : Generic Ω G) (m : p ∈ G)
    (k : Assured V M.edges p H F x y n w) : Fulfils M g H F x y n w :=
  (fulfils_iff M g _ _ _ _ _ _).mp
    ((satisfaction M g _ _).mpr ⟨_,m,k⟩)

end IU13B1.Prior
