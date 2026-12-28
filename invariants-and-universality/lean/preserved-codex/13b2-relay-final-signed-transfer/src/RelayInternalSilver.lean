import RelayInternalExtension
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

open FirstOrder
abbrev SectionObj (V : ZFCModel.{0}) (U : V.obj) := {x : V.obj // V.mem x U}

@[instance_reducible]
def sectionStructure (V : ZFCModel.{0}) (U : V.obj) : SilverLanguage.Structure (SectionObj V U) where
  funMap := fun {_} f => nomatch f
  RelMap := fun {n} r v =>
    let w : Fin 2 → SectionObj V U := (show n = 2 from r.down) ▸ v
    V.mem (w 0).val (w 1).val

variable {ι : Type} {h : Nat}

theorem sectionTerm (t : SilverLanguage.Term ι) (a : ι → Nat) (u : ι → SectionObj V U)
    (s : Nat → V.obj) (d : ∀ i, s (a i) = (u i).val) :
    s (a (silverSlot t)) =
      (@Language.Term.realize SilverLanguage _ (sectionStructure V U) ι u t).val := by
  cases t with
  | var i => exact d i
  | func f _ => exact nomatch f

theorem sectionRealize (r : SilverLanguage.BoundedFormula ι h) (a : ι → Nat)
    (b : Fin h → Nat) (u : ι → SectionObj V U) (v : Fin h → SectionObj V U)
    (s : Nat → V.obj) (d : ∀ i, s (a i) = (u i).val) (g : ∀ i, s (b i) = (v i).val) :
    Sat V U s (silverCode r a b) ↔
      @Language.BoundedFormula.Realize SilverLanguage _ (sectionStructure V U) ι h r u v := by
  induction r generalizing a u s with
  | falsum => exact Iff.rfl
  | equal t w =>
    have m : ∀ i, s (Sum.elim a b i) = (Sum.elim u v i).val := Sum.rec d g
    exact (iff_of_eq (congrArg₂ Eq (sectionTerm t _ _ s m) (sectionTerm w _ _ s m))).trans
      Subtype.ext_iff.symm
  | rel r t =>
    have m : ∀ i, s (Sum.elim a b i) = (Sum.elim u v i).val := Sum.rec d g
    obtain ⟨r⟩ := r
    subst r
    exact iff_of_eq (congrArg₂ V.mem (sectionTerm (t 0) _ _ s m) (sectionTerm (t 1) _ _ s m))
  | imp p q i j => exact imp_congr (i a b u v s d g) (j a b u v s d g)
  | all p i =>
    have l (x : SectionObj V U) (k : Fin (_+1)) :
        push x.val s ((Fin.snoc (Nat.succ ∘ b) 0 : Fin (_+1) → Nat) k) =
          ((Fin.snoc v x : Fin (_+1) → SectionObj V U) k).val := by
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [Fin.snoc_last]
        rfl
      simp only [Fin.snoc_castSucc]
      exact g j
    have z (x : SectionObj V U) := i (Nat.succ ∘ a) (Fin.snoc (Nat.succ ∘ b) 0)
      u (Fin.snoc v x) (push x.val s) (fun j => d j) (l x)
    exact ⟨fun e x => (z x).mp (e x.val x.property),fun e x m => (z ⟨x,m⟩).mpr (e ⟨x,m⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
