import B2ClosedTrack
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

def encodedDrop (V : ZFCModel.{0}) (F d X f : V.obj) :=
  ∀ a b i j, V.mem a F → V.mem b F → V.atPair d a i → V.atPair d b j →
    V.mem i X → V.mem j X → child V V.omega a b → V.mem (V.app f j) (V.app f i)

theorem encode_section_rank (w : words V F) (m : V.Map d F V.omega)
    (l : V.InjOn d F) (v : valid V F d X) (a : real V X)
    (p : ¬branch V V.omega d X) (s : V.sub V.omegaOne κ) :
    ∃ f, V.Map f V.omega κ ∧ encodedDrop V F d X f := by
  obtain ⟨W,k⟩ := tree_set V F d
  obtain ⟨t,top⟩ := IU13B.ModelBT.cantor_topology V
  obtain ⟨b,B⟩ := IU13B.ModelBT.generated V (fun _ h => ((top _).mp h).1)
  obtain ⟨A,c,j⟩ := singleton_event top B a
  have z : V.sub A W := fun _ h => (j _).mp h ▸ (k _).mpr ⟨a,v,p⟩
  obtain ⟨β,J,q,βo,_,r,_⟩ := borel_ranks w m l k top B c z
  obtain ⟨_,e⟩ := V.relate V.omega κ (push X (push d (V.env q)))
    (fun u => V.mem (u 0) (u 2) → ∀ t h, V.atPair (u 3) t (u 0) →
      h = V.ordered (u 2) t → V.atPair (u 4) h (u 1)) (by sets16410)
  change V.Rel V.omega κ _ (fun i y => V.mem i X → ∀ t h, V.atPair d t i →
    h = V.ordered X t → V.atPair q h y) at e
  have atX := (j X).mpr rfl
  obtain ⟨f,y,b⟩ := select e (by
    intro i _
    by_cases u : V.mem i X ∧ ∃ a, V.atPair d a i
    · obtain ⟨g,t,u⟩ := u
      have n := (r.domain _).mpr ⟨_,_,atX,⟨_,u,g⟩,rfl⟩
      obtain ⟨v,h⟩ := r.map.2 _ n
      refine ⟨_,s _ ((IU13B.ModelBT.Wadge.Rank.first V).1.1.1 _ βo _ v),?_⟩
      rintro _ a k g' rfl
      have z := l _ _ (pair_domain m u).1 (pair_domain m g').1
        ((map_at m u).trans (map_at m g').symm)
      exact z ▸ h
    exact ⟨_,s _ ((IU13B.ModelBT.Wadge.Rank.first V).1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1),
      fun g a _ v _ => (u ⟨g,a,v⟩).elim⟩)
  have eq (x i) (a : V.atPair d x i) (u : V.mem i X) :
      V.app f i = value V q X x :=
    (map_at r.map (b _ (pair_domain m a).2 u _ _ a rfl)).symm
  refine ⟨f,y,?_⟩
  intro x t i j _ _ u v g h a
  rw [eq _ _ v h,eq _ _ u g]
  exact (r.equation _ _ atX ⟨_,u,g⟩ _).mpr ⟨_,a,⟨_,v,h⟩,.inl rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
