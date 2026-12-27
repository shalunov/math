import IU331SameHost
import IU311LiteralOrdinary

/-! §3.3.1, ordinary arm. Bind the public §3.1.1 theorem on its literal
padded lift and one unary observation. -/
open scoped IU311FiniteSymbols
namespace InvariantsUniversality.Universal
open InvariantsUniversality.Layer InvariantsUniversality.Palette Set MeasureTheory
universe w
variable {R Y : Type*} [MeasurableSpace R]

theorem printedUnary : UnaryProjection := by
  intro I _ k _ f hf g l ml el
  obtain ⟨L,hL,eL⟩ := SameHost.observation g l ml el
  let A : ∀ _ : Unit, IU311Omit.ListObservation 1 :=
    fun _ => ⟨fun z => g (z 0),L,hL,fun {_ _} h => eL h⟩
  obtain ⟨e,_,r⟩ := IU311LiteralOrdinary.printed_3_1_1_ZFC k (fun _ => ℕ) f
    (fun i => SameHost.readable (f i) (Set.to_countable _) (hf i)) (fun _ : Unit => 1) A
  obtain ⟨p,mp,hp⟩ := r.borel
  have h := SameHost.copyLift e p mp hp
  refine ⟨e,_,h.1,h.2,fun n _ x => SameHost.shapes e x (r.shapes n x),
    fun i z v eq => r.ordinals i z v (SameHost.ordinalInput z v eq),?_⟩
  have u := r.unary (.inl ()) rfl
  exact SameHost.unary (g ∘ e) (IU311OrdinaryWhole.Core A e) u.pieces u.every_infinite

theorem printed_3_3_1_ZFC (H : Host R Y) (J₀ : Copy H.π) :
    let r := hcReader H
    (∀ m, 0 < m → Function.Surjective (r.read m) ∧
      Function.Surjective (descend (r.read m)) ∧
      (∀ a, MeasurableSet (fiber H.π (r.read m) a)) ∧
      (∀ o, MeasurableSet (fiber H.π (fun z : Fin m ↪ Y =>
        descend (r.read m) (powersetCard.ofFinEmb m Y z)) o)) ∧
      ∀ σ z, r.read m (reindex σ z) = σ • r.read m z) ∧
    (∀ J : Copy H.π, Realizes r J) ∧
    ∀ (J : Copy H.π) {I D : Type*} [Countable I] [Countable D]
      (p : I → Test.{_,_,w} H.π) (q : D → UTest.{_,_,w} H.π),
      ∃ K : Copy H.π, Further J K ∧ Aligned r K ∧ Realizes r K ∧
        Factors r K p q ∧ Reflected H r K p q := by
  exact reflected_zfc.{w} H printedUnary J₀
end InvariantsUniversality.Universal
