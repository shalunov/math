import WeftGatherNodes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}

theorem node_heights (n : nodeBank V N) (a : admissibleNodes V (C V) N V.omega A) :
    ∃ f δ, V.mem δ V.omegaOne ∧ V.Map f A δ ∧
      ∀ α B, V.atPair A α B → V.app f (V.ordered α B) = α := by
  obtain ⟨_,w⟩ := V.relate A V.omegaOne (V.env A)
    (fun t => ∃ B, t 0 = V.ordered (t 1) B) (by int16410)
  obtain ⟨f,m,p⟩ := select w fun x i => by
    obtain ⟨_,_,b,_,k⟩ := (n x).mp (a.1 _ i)
    exact ⟨_,b,_,k⟩
  obtain ⟨Y,h⟩ := image_graph m
  obtain ⟨r,c,q⟩ := h a.2.1
  obtain ⟨δ,d,l⟩ := first_bound r c
  refine ⟨f,δ,d,⟨m.1,fun _ i => ⟨l _ ((q _).mpr ⟨_,i,rfl⟩),(m.2 _ i).2⟩⟩,?_⟩
  intro α B i
  obtain ⟨_,u⟩ := p _ i
  exact (ordered_inj (M := V) u).1.symm

theorem add_root (n : nodeBank V N) (s : classes V N S)
    (a : admissibleNodes V (C V) N V.omega A) (b : V.sub B (C V))
    (r : V.sub Y A) (h : V.mem u (C V)) (v : equation V (C V) Y u B) : V.mem B S := by
  obtain ⟨f,δ,d,m,q⟩ := node_heights n a
  obtain ⟨X,c,l⟩ := count_union a.2.1 (single_count V (V.ordered δ B))
  have j (x) : V.mem x X ↔ V.mem x A ∨ x = V.ordered δ B := by
    exact (l _).trans (or_congr Iff.rfl ((V.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))))
  have p : V.sub A X := fun _ t => (j _).mpr (.inl t)
  refine (s _).mpr ⟨b,X,⟨?_,c,?_⟩,δ,(j _).mpr (.inr rfl)⟩
  · intro x t
    exact ((j _).mp t).elim (a.1 _) fun k => (n _).mpr ⟨_,_,d,(V.laws.power_spec _ _).mpr b,k⟩
  intro α D k
  rcases (j _).mp k with e|e
  · exact larger_makes (a.2.2 _ _ e) p
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  refine ⟨Y,u,fun _ t => p _ (r _ t),h,?_,v⟩
  intro i z t
  have g := r _ t
  exact q _ _ g ▸ (m.2 _ g).1

end IU13B2.Dyadic.InternalTree.Loom
