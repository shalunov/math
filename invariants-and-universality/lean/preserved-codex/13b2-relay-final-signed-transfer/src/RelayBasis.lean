import RelayIterate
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

def necessities (V : ZFCModel.{0}) (H o z : V.obj) :=
  choices V H o z ∧ sections V H ∧ placement V H

theorem necessities_code : portableLaw necessities :=
  ciAnd ciChoices (ciAnd ciSections ciPlacement)

theorem exact_basis (h : FirstTrace.Fragment V H) (d : necessities V H V.omega V.empty) :
    Basis V H := by
  obtain ⟨⟨u,v⟩,⟨c,j⟩,w⟩ := d
  refine ⟨h.transitive,h.omega,h.ordered,fun a b => h.merge a (h.pair b b),
    h.diff,?_,?_,fun m n l y => c _ m _ n _ l _ y,
    fun m n => j _ m _ n,?_⟩
  · intro a e m n r
    obtain ⟨_,p,k,q⟩ := u _ m _ n r
    exact ⟨_,p,k,fun i l => q _ l _ (k.2 i l).1 (k.2 i l).2⟩
  · intro a f x m n g l
    obtain ⟨_,p,k,i,d⟩ := v _ m _ n g _ l
    refine ⟨_,p,k,i,?_⟩
    rintro z y t b e r rfl
    obtain ⟨_,l',e'⟩ := k.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e'
    obtain ⟨_,_,j',b'⟩ := d _ l' _ (k.2 _ l').1 _ (by
      rw [←map_at g r]
      exact (g.2 _ (k.2 _ l').1).1) e r
    exact j' ▸ b'
  intro a t e m n l r
  obtain ⟨_,i,_,b,u,z⟩ := w _ m _ n _ l (by
    intro x p
    obtain ⟨_,q,_⟩ := r _ p
    exact ⟨_,q⟩)
  exact ⟨_,_,i,b,u,fun x p => z _ p _ (u.2 _ p).1 (u.2 _ p).2⟩

theorem PrefixView.strengthen [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    {J : (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → Prop}
    (j : portableLaw J) (u : codeOf j ∈ l)
    (k₀ : ∀ V : ZFCModel.{0}, ∀ H, SetAlgebra V H → allSubsets V H →
      holdsImages V H → V.mem V.omega H → J V H V.omega V.empty) :
    J E (readDomain e D G₀) E.omega E.empty := by
  obtain ⟨r,m,w,z,b⟩ := v.parameters
  have eq : ∀ V : ZFCModel.{0}, ∀ H, V.isTrans H → ∀ r : Nat → V.obj,
      (∀ n, V.mem (r n) H) → (Sat V H r (codeOf j) ↔ J V H (r 0) (r 1)) :=
    Classical.choose_spec j
  have dom := v.realized.2.2.2.2.2
  rw [←w,←z]
  apply (eq E _ v.realized.1 (localValue e G₀ f ∘ r)
    (fun a => (dom _).mpr ⟨_,m a,rfl⟩)).mp
  apply v.transfer u m
  intro Z i I g
  let a := s₁.before g
  let N := s₁.site
  have h := ambient_algebra N a v.large v.carrier i
  have d := (ambient_semantics N a i).domain
  have w' : ∀ n, (extension N a).mem ((a.name ∘ r) n) (a.name Z) :=
    fun n => (d _).mpr ⟨_,v.w.c.hull.inside _ (m n),rfl⟩
  apply (eq _ _ h.trans _ w').mpr
  have q : (a.name ∘ r) 0 = (extension N a).omega := (b I g).1
  have q' : (a.name ∘ r) 1 = (extension N a).empty := (b I g).2
  exact (congrArg₂ (J (extension N a) (a.name Z)) q q').mpr
    (k₀ _ _ h (ambient_subsets N a v.large v.carrier i) (ambient_images N a v.large v.carrier i)
      ((congrArg (fun x => (extension N a).mem x (a.name Z)) q).mp (w' 0)))

end IU13B2.Dyadic.InternalTree.Loom
