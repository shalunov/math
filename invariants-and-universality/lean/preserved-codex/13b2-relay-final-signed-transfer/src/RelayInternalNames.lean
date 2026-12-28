import RelayInternalBoundary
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
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def preparedNames (V : ZFCModel.{0}) (A : V.obj) :=
  bothWays V A ∧ (∀ H, keepsChecks V H A) ∧
    ∀ H P L, V.mem P A → V.mem L A → NameCuts V H P L A

theorem needSampleNames (V : ZFCModel.{0}) : Needs V (preparedNames V) :=
  (needWays V).both ((want_ground V).both (needsNames V))

noncomputable def requestNames (V : ZFCModel.{0}) (l : List Formula) :=
  (needSampleNames V).choose ++ l

theorem SampleExtension.names
    (h : SampleExtension M (requestNames V l) forms X A U f B Y G) :
    preparedNames V A :=
  (needSampleNames V).choose_spec A (fun _ i => h.hull.honest _
    (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl i))))

theorem SampleExtension.slice
    (h : SampleExtension M (requestNames V l) forms X A U f B Y G) :
    NameSlice M X A U f [] G :=
  ⟨h.hull.transitive,h.hull.c,h.names.2.2 _ _ _ h.elect.hasP h.elect.hasL,h.elect.localF⟩

theorem SampleExtension.checked
    (h : SampleExtension M (requestNames V l) forms X A U f B Y G)
    (m : V.mem x A) (n : V.mem a A) (j : Checked V M.carrier x a) :
    sampleName V B f a = V.app f x :=
  h.slice.checked h.visible (h.names.2.1 _) h.elect.hasP m n j

theorem SampleExtension.label
    (h : SampleExtension M (requestNames V l) forms X A U f B Y G)
    (n : V.mem N A) (r : genericLabel V M.carrier N) :
    sampleName V B f N = B := by
  have c := h.hull.c
  apply V.laws.ext
  intro z
  change V.mem z (localValue (diagonal V) B f N) ↔ _
  rw [localValue,Rise.interpret_iff,h.visible]
  constructor
  · rintro ⟨u,b,rfl⟩
    obtain ⟨i,m,rfl⟩ := (collapse_cover c (diagonal V)).mp
      (Read.stays (trans_image (diagonal V) c.transitive)
        ((collapse_cover c (diagonal V)).mpr ⟨_,n,rfl⟩) b)
    obtain ⟨p,j,k⟩ := (collapse_live c h.visible h.elect.localF n m).mp b
    have d := (h.elect.localF.inside _ j).1
    exact ⟨_,(own_iff c d).mpr j,(h.checked d m (r.2 _ _ k)).symm⟩
  rintro ⟨_,⟨p,i,j,rfl⟩,rfl⟩
  obtain ⟨u,m,k⟩ := h.names.1.2 _ _ n i (r.1 p (h.elect.localF.inside _ j).2)
  exact ⟨_,(collapse_live c h.visible h.elect.localF n m).mpr ⟨_,j,k⟩,
    h.checked i m (r.2 _ _ k)⟩

end IU13B2.Dyadic.InternalTree.Loom
