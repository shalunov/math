import NameCollection1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {depth : ℕ} {ρ : Assign S.{u}}
  {t w : Term B} {a b : S.{u}} {f g : Fml B} {p q : Prop}

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def Fml.plain  (z X e m r o : Term B) : Fml B :=
  (Fml.equal z (Term.pair (Term.pair X e) (Term.pair (Term.pair m r) o)))

def Here.plain (_s : Scene M B)  (z₀ X₀ e₀ m₀ r₀ o₀ : S.{u}) : Prop :=
  (PSet.Equiv z₀ (pairSet (pairSet X₀ e₀) (pairSet (pairSet m₀ r₀) o₀)))

theorem Runs.plain  {z X e m r o : Term B} {z₀ X₀ e₀ m₀ r₀ o₀ : S.{u}}
    (hz : Read s depth ρ z z₀)
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (ho : Read s depth ρ o o₀)
    : Runs s depth ρ (Fml.plain  z X e m r o) (Here.plain s  z₀ X₀ e₀ m₀ r₀ o₀) :=
  (Runs.equal hz (Read.pair (Read.pair hX he) (Read.pair (Read.pair hm hr) ho)))

def Fml.eligible  (X e m r o K : Term B) : Fml B :=
  (Fml.both (Fml.group X e m r o)
    (Fml.both (Fml.weightLE o K)
     (Fml.either (Fml.existsV fun D => (Fml.existsV fun Z => (Fml.compatible X o D Z)))
      (Fml.invariant X e m r o))))

def Here.eligible (_s : Scene M B)  (X₀ e₀ m₀ r₀ o₀ K₀ : S.{u}) : Prop :=
  ((Here.group _s X₀ e₀ m₀ r₀ o₀) ∧
    ((Here.weightLE _s o₀ K₀) ∧
     ((∃ D ∈ _s.V, (∃ Z ∈ _s.V, (Here.compatible _s X₀ o₀ D Z))) ∨ (Here.invariant _s X₀ e₀ m₀ r₀ o₀))))

theorem Runs.eligible  {X e m r o K : Term B} {X₀ e₀ m₀ r₀ o₀ K₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (ho : Read s depth ρ o o₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.eligible  X e m r o K) (Here.eligible s  X₀ e₀ m₀ r₀ o₀ K₀) :=
  (Runs.both (Runs.group hX he hm hr ho)
    (Runs.both (Runs.weightLE ho hK)
     (Runs.either (Runs.existsV fun _ =>
       (Runs.existsV fun _ => (Runs.compatible hX.wk.wk ho.wk.wk Read.here.wk Read.here)))
      (Runs.invariant hX he hm hr ho))))

def Fml.hosts  (T K : Term B) : Fml B :=
  (Fml.allIn T fun z =>
    (Fml.existsV fun X =>
     (Fml.existsV fun e =>
      (Fml.existsV fun m =>
       (Fml.existsV fun r =>
        (Fml.existsV fun o => (Fml.both (Fml.plain z X e m r o) (Fml.eligible X e m r o K))))))))

def Here.hosts (_s : Scene M B)  (T₀ K₀ : S.{u}) : Prop :=
  (∀ z ∈ T₀, (∃ X ∈ _s.V, (∃ e ∈ _s.V, (∃ m ∈ _s.V, (∃ r ∈ _s.V, (∃ o ∈ _s.V, ((Here.plain _s z X e m r o) ∧ (Here.eligible _s X e m r o K₀))))))))

theorem Runs.hosts  {T K : Term B} {T₀ K₀ : S.{u}}
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.hosts  T K) (Here.hosts s  T₀ K₀) :=
  (Runs.allIn hT fun _ =>
    (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.existsV fun _ =>
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.both (Runs.plain Read.here.wk.wk.wk.wk.wk
           Read.here.wk.wk.wk.wk
           Read.here.wk.wk.wk
           Read.here.wk.wk
           Read.here.wk
           Read.here)
          (Runs.eligible Read.here.wk.wk.wk.wk
           Read.here.wk.wk.wk
           Read.here.wk.wk
           Read.here.wk
           Read.here
           hK.wk.wk.wk.wk.wk.wk))))))))

def Fml.tag  (z y K : Term B) : Fml B :=
  (Fml.existsV fun X =>
    (Fml.existsV fun e =>
     (Fml.existsV fun m =>
      (Fml.existsV fun r =>
       (Fml.existsV fun o =>
        (Fml.existsV fun a =>
         (Fml.both (Fml.plain z X e m r o) (Fml.both (Fml.row y X e m r o a) (Fml.weightLE o K)))))))))

def Here.tag (_s : Scene M B)  (z₀ y₀ K₀ : S.{u}) : Prop :=
  (∃ X ∈ _s.V, (∃ e ∈ _s.V, (∃ m ∈ _s.V, (∃ r ∈ _s.V, (∃ o ∈ _s.V, (∃ a ∈ _s.V, ((Here.plain _s z₀ X e m r o) ∧ ((Here.row _s y₀ X e m r o a) ∧ (Here.weightLE _s o K₀)))))))))

theorem Runs.tag  {z y K : Term B} {z₀ y₀ K₀ : S.{u}}
    (hz : Read s depth ρ z z₀)
    (hy : Read s depth ρ y y₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.tag  z y K) (Here.tag s  z₀ y₀ K₀) :=
  (Runs.existsV fun _ =>
    (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.existsV fun _ =>
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.both (Runs.plain hz.wk.wk.wk.wk.wk.wk
           Read.here.wk.wk.wk.wk.wk
           Read.here.wk.wk.wk.wk
           Read.here.wk.wk.wk
           Read.here.wk.wk
           Read.here.wk)
          (Runs.both (Runs.row hy.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk
            Read.here.wk.wk.wk
            Read.here.wk.wk
            Read.here.wk
            Read.here)
           (Runs.weightLE Read.here.wk hK.wk.wk.wk.wk.wk.wk)))))))))

def Fml.excluded  (T X m o : Term B) : Fml B :=
  (Fml.allIn T fun z =>
    (Fml.forallV fun Y =>
     (Fml.forallV fun a =>
      (Fml.forallV fun b =>
       (Fml.forallV fun c =>
        (Fml.forallV fun d =>
         (Fml.imp (Fml.plain z Y a b c d) (Fml.forallV fun f => (Fml.neg (Fml.embedding X m o Y b d f))))))))))

def Here.excluded (_s : Scene M B)  (T₀ X₀ m₀ o₀ : S.{u}) : Prop :=
  (∀ z ∈ T₀, (∀ Y ∈ _s.V, (∀ a ∈ _s.V, (∀ b ∈ _s.V, (∀ c ∈ _s.V, (∀ d ∈ _s.V, ((Here.plain _s z Y a b c d) → (∀ f ∈ _s.V, (¬ (Here.embedding _s X₀ m₀ o₀ Y b d f))))))))))

theorem Runs.excluded  {T X m o : Term B} {T₀ X₀ m₀ o₀ : S.{u}}
    (hT : Read s depth ρ T T₀)
    (hX : Read s depth ρ X X₀)
    (hm : Read s depth ρ m m₀)
    (ho : Read s depth ρ o o₀)
    : Runs s depth ρ (Fml.excluded  T X m o) (Here.excluded s  T₀ X₀ m₀ o₀) :=
  (Runs.allIn hT fun _ =>
    (Runs.forallV fun _ =>
     (Runs.forallV fun _ =>
      (Runs.forallV fun _ =>
       (Runs.forallV fun _ =>
        (Runs.forallV fun _ =>
         (Runs.imp (Runs.plain Read.here.wk.wk.wk.wk.wk
           Read.here.wk.wk.wk.wk
           Read.here.wk.wk.wk
           Read.here.wk.wk
           Read.here.wk
           Read.here)
          (Runs.forallV fun _ =>
           (Runs.neg (Runs.embedding hX.wk.wk.wk.wk.wk.wk.wk
             hm.wk.wk.wk.wk.wk.wk.wk
             ho.wk.wk.wk.wk.wk.wk.wk
             Read.here.wk.wk.wk.wk.wk
             Read.here.wk.wk.wk
             Read.here.wk
             Read.here))))))))))

end IU1795.Forcing
end
