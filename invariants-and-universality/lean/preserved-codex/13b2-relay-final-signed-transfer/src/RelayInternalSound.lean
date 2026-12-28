import RelayInternalPossibility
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

theorem sample_sufficient (M : Presentation O) (h : sampleTest M φ r₀ S) :
    canEvaluate M φ r₀ := by
  obtain ⟨X,A,U,f,B,Y,G,h,_,b,⟨N,i,m⟩,j⟩ := h
  have e : SampleExtension M (requestNames V (needList V [φ]).choose) [φ] X A U f B Y G :=
    h.extension
  have l := (e.names.2.1 X _ e.elect.hasP).1
  obtain ⟨a,k,n⟩ := l _ e.hull.c.hull.nat
  choose s r t using fun d => l _ (b d)
  have q : allChecked M r₀ s := t
  obtain ⟨p,u,w⟩ := (e.sampled_iff (List.mem_singleton_self φ) m i n k q b r).mp j
  exact ⟨p,(M.valid _).mp (h.elect.localF.inside _ u).2,
    fun {_} g z => (evaluated_iff M g φ q m n).mpr ⟨_,z,w⟩⟩

theorem sample_iff [Countable V.obj] (M : Presentation O)
    (u : finiteSlots r₀) (k : Count V S) (φ : Formula) :
    canEvaluate M φ r₀ ↔ sampleTest M φ r₀ S :=
  ⟨sample_needed M u k,sample_sufficient M⟩

theorem evaluated_probe (M : Presentation O) (g : Generic O G) (r : GraphReader V)
    (a : ∃ K b w, runs r (checkInclusion M g) K b w) (π z x y : V.obj) (β : Prop) :
    codedRun M g r π z x y β ↔
      evaluated M g (probe_formula β).choose (putTest (readArgs V r π z) x y) := by
  refine ((instant_iff M g r a π z x y β).trans (tested_probe _ _ _ _ _ _ _ _).symm).trans ?_
  rw [(checkInclusion M g).natural]
  exact ((probe_formula β).choose_spec _ _).symm

theorem coded_sample [Countable V.obj] (M : Presentation O) (r : GraphReader V)
    (a : readsGraph M r Q₀ R₀ p q τ) (k : Count V S) (π z x y : V.obj) (β : Prop) :
    codedPossible M r π z x y β ↔
      sampleTest M (probe_formula β).choose (putTest (readArgs V r π z) x y) S := by
  rw [←sample_iff M (graph_slots _ _ _ _ _) k]
  constructor
  · rintro ⟨v,i,j⟩
    exact ⟨v,i,fun {_} g t => (evaluated_probe M g r (a.2.2 g).1 _ _ _ _ _).mp (j g t)⟩
  rintro ⟨v,i,j⟩
  exact ⟨v,i,fun {_} g t => (evaluated_probe M g r (a.2.2 g).1 _ _ _ _ _).mpr (j g t)⟩

end IU13B2.Dyadic.InternalTree.Loom
