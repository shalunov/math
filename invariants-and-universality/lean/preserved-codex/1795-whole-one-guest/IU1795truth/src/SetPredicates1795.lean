import CompositionalTruth1795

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

def Fml.included  (a b : Term B) : Fml B :=
  (Fml.allIn a fun i => (Fml.has i b))

def Here.included  (_s : Scene M B) (a₀ b₀ : S.{u}) : Prop :=
  (∀ i ∈ a₀, (i ∈ b₀))

theorem Runs.included  {a b : Term B} {a₀ b₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    : Runs s depth ρ (Fml.included  a b) (Here.included  s a₀ b₀) :=
  (Runs.allIn ha fun _ => (Runs.has Read.here hb.wk))

def Fml.function  (a b f : Term B) : Fml B :=
  (Fml.both (Fml.allIn f fun z =>
     (Fml.someIn a fun i => (Fml.someIn b fun j => (Fml.equal z (Term.pair i j)))))
    (Fml.allIn a fun i =>
     (Fml.both (Fml.someIn b fun j => (Fml.has (Term.pair i j) f))
      (Fml.allIn b fun j =>
       (Fml.allIn b fun l =>
        (Fml.imp (Fml.has (Term.pair i j) f) (Fml.imp (Fml.has (Term.pair i l) f) (Fml.equal j l))))))))

def Here.function  (_s : Scene M B) (a₀ b₀ f₀ : S.{u}) : Prop :=
  ((∀ z ∈ f₀, (∃ i ∈ a₀, (∃ j ∈ b₀, (PSet.Equiv z (pairSet i j))))) ∧
    (∀ i ∈ a₀, ((∃ j ∈ b₀, ((pairSet i j) ∈ f₀)) ∧
      (∀ j ∈ b₀, (∀ l ∈ b₀, (((pairSet i j) ∈ f₀) → (((pairSet i l) ∈ f₀) → (PSet.Equiv j l))))))))

theorem Runs.function  {a b f : Term B} {a₀ b₀ f₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hf : Read s depth ρ f f₀)
    : Runs s depth ρ (Fml.function  a b f) (Here.function  s a₀ b₀ f₀) :=
  (Runs.both (Runs.allIn hf fun _ =>
     (Runs.someIn ha.wk fun _ =>
      (Runs.someIn hb.wk.wk fun _ => (Runs.equal Read.here.wk.wk (Read.pair Read.here.wk Read.here)))))
    (Runs.allIn ha fun _ =>
     (Runs.both (Runs.someIn hb.wk fun _ => (Runs.has (Read.pair Read.here.wk Read.here) hf.wk.wk))
      (Runs.allIn hb.wk fun _ =>
       (Runs.allIn hb.wk.wk fun _ =>
        (Runs.imp (Runs.has (Read.pair Read.here.wk.wk Read.here.wk) hf.wk.wk.wk)
         (Runs.imp (Runs.has (Read.pair Read.here.wk.wk Read.here) hf.wk.wk.wk)
          (Runs.equal Read.here.wk Read.here))))))))

def Fml.square  (a b : Term B) : Fml B :=
  (Fml.forallV fun z =>
    (Fml.iff (Fml.has z b) (Fml.someIn a fun i => (Fml.someIn a fun j => (Fml.equal z (Term.pair i j))))))

def Here.square  (_s : Scene M B) (a₀ b₀ : S.{u}) : Prop :=
  (∀ z ∈ _s.V, ((z ∈ b₀) ↔ (∃ i ∈ a₀, (∃ j ∈ a₀, (PSet.Equiv z (pairSet i j))))))

theorem Runs.square  {a b : Term B} {a₀ b₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    : Runs s depth ρ (Fml.square  a b) (Here.square  s a₀ b₀) :=
  (Runs.forallV fun _ =>
    (Runs.iff (Runs.has Read.here hb.wk)
     (Runs.someIn ha.wk fun _ =>
      (Runs.someIn ha.wk.wk fun _ => (Runs.equal Read.here.wk.wk (Read.pair Read.here.wk Read.here))))))

def Fml.atMost  (a b : Term B) : Fml B :=
  (Fml.existsV fun g =>
    (Fml.both (Fml.allIn b fun i =>
      (Fml.allIn a fun j =>
       (Fml.allIn a fun l =>
        (Fml.imp (Fml.has (Term.pair i j) g) (Fml.imp (Fml.has (Term.pair i l) g) (Fml.equal j l))))))
     (Fml.allIn a fun j => (Fml.someIn b fun i => (Fml.has (Term.pair i j) g)))))

def Here.atMost  (_s : Scene M B) (a₀ b₀ : S.{u}) : Prop :=
  (∃ g ∈ _s.V, ((∀ i ∈ b₀, (∀ j ∈ a₀, (∀ l ∈ a₀, (((pairSet i j) ∈ g) → (((pairSet i l) ∈ g) → (PSet.Equiv j l)))))) ∧
     (∀ j ∈ a₀, (∃ i ∈ b₀, ((pairSet i j) ∈ g)))))

theorem Runs.atMost  {a b : Term B} {a₀ b₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    : Runs s depth ρ (Fml.atMost  a b) (Here.atMost  s a₀ b₀) :=
  (Runs.existsV fun _ =>
    (Runs.both (Runs.allIn hb.wk fun _ =>
      (Runs.allIn ha.wk.wk fun _ =>
       (Runs.allIn ha.wk.wk.wk fun _ =>
        (Runs.imp (Runs.has (Read.pair Read.here.wk.wk Read.here.wk) Read.here.wk.wk.wk)
         (Runs.imp (Runs.has (Read.pair Read.here.wk.wk Read.here) Read.here.wk.wk.wk)
          (Runs.equal Read.here.wk Read.here))))))
     (Runs.allIn ha.wk fun _ =>
      (Runs.someIn hb.wk.wk fun _ => (Runs.has (Read.pair Read.here Read.here.wk) Read.here.wk.wk)))))

def Fml.short  (a b : Term B) : Fml B :=
  (Fml.someIn b fun i => (Fml.atMost a i))

def Here.short  (_s : Scene M B) (a₀ b₀ : S.{u}) : Prop :=
  (∃ i ∈ b₀, (Here.atMost _s a₀ i))

theorem Runs.short  {a b : Term B} {a₀ b₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    : Runs s depth ρ (Fml.short  a b) (Here.short  s a₀ b₀) :=
  (Runs.someIn hb fun _ => (Runs.atMost ha.wk Read.here))

def Fml.inject  (a b f : Term B) : Fml B :=
  (Fml.both (Fml.function a b f)
    (Fml.allIn b fun j =>
     (Fml.allIn a fun i =>
      (Fml.allIn a fun l =>
       (Fml.imp (Fml.has (Term.pair i j) f) (Fml.imp (Fml.has (Term.pair l j) f) (Fml.equal i l)))))))

def Here.inject  (_s : Scene M B) (a₀ b₀ f₀ : S.{u}) : Prop :=
  ((Here.function _s a₀ b₀ f₀) ∧
    (∀ j ∈ b₀, (∀ i ∈ a₀, (∀ l ∈ a₀, (((pairSet i j) ∈ f₀) → (((pairSet l j) ∈ f₀) → (PSet.Equiv i l)))))))

theorem Runs.inject  {a b f : Term B} {a₀ b₀ f₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hf : Read s depth ρ f f₀)
    : Runs s depth ρ (Fml.inject  a b f) (Here.inject  s a₀ b₀ f₀) :=
  (Runs.both (Runs.function ha hb hf)
    (Runs.allIn hb fun _ =>
     (Runs.allIn ha.wk fun _ =>
      (Runs.allIn ha.wk.wk fun _ =>
       (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here.wk.wk) hf.wk.wk.wk)
        (Runs.imp (Runs.has (Read.pair Read.here Read.here.wk.wk) hf.wk.wk.wk)
         (Runs.equal Read.here.wk Read.here)))))))

def Fml.bijective  (a b : Term B) : Fml B :=
  (Fml.existsV fun g =>
    (Fml.both (Fml.function a b g)
     (Fml.both (Fml.allIn b fun j => (Fml.someIn a fun i => (Fml.has (Term.pair i j) g)))
      (Fml.allIn b fun j =>
       (Fml.allIn a fun i =>
        (Fml.allIn a fun l =>
         (Fml.imp (Fml.has (Term.pair i j) g) (Fml.imp (Fml.has (Term.pair l j) g) (Fml.equal i l)))))))))

def Here.bijective  (_s : Scene M B) (a₀ b₀ : S.{u}) : Prop :=
  (∃ g ∈ _s.V, ((Here.function _s a₀ b₀ g) ∧
     ((∀ j ∈ b₀, (∃ i ∈ a₀, ((pairSet i j) ∈ g))) ∧
      (∀ j ∈ b₀, (∀ i ∈ a₀, (∀ l ∈ a₀, (((pairSet i j) ∈ g) → (((pairSet l j) ∈ g) → (PSet.Equiv i l)))))))))

theorem Runs.bijective  {a b : Term B} {a₀ b₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    : Runs s depth ρ (Fml.bijective  a b) (Here.bijective  s a₀ b₀) :=
  (Runs.existsV fun _ =>
    (Runs.both (Runs.function ha.wk hb.wk Read.here)
     (Runs.both (Runs.allIn hb.wk fun _ =>
       (Runs.someIn ha.wk.wk fun _ => (Runs.has (Read.pair Read.here Read.here.wk) Read.here.wk.wk)))
      (Runs.allIn hb.wk fun _ =>
       (Runs.allIn ha.wk.wk fun _ =>
        (Runs.allIn ha.wk.wk.wk fun _ =>
         (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here.wk.wk) Read.here.wk.wk.wk)
          (Runs.imp (Runs.has (Read.pair Read.here Read.here.wk.wk) Read.here.wk.wk.wk)
           (Runs.equal Read.here.wk Read.here)))))))))

def Fml.cardinal  (a : Term B) : Fml B :=
  (Fml.allIn a fun i => (Fml.neg (Fml.atMost a i)))

def Here.cardinal  (_s : Scene M B) (a₀ : S.{u}) : Prop :=
  (∀ i ∈ a₀, (¬ (Here.atMost _s a₀ i)))

theorem Runs.cardinal  {a : Term B} {a₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    : Runs s depth ρ (Fml.cardinal  a) (Here.cardinal  s a₀) :=
  (Runs.allIn ha fun _ => (Runs.neg (Runs.atMost ha.wk Read.here)))

def Fml.powers  (a b : Term B) : Fml B :=
  (Fml.existsV fun r =>
    (Fml.both (Fml.forallV fun i => (Fml.iff (Fml.has i r) (Fml.included i a))) (Fml.bijective b r)))

def Here.powers  (_s : Scene M B) (a₀ b₀ : S.{u}) : Prop :=
  (∃ r ∈ _s.V, ((∀ i ∈ _s.V, ((i ∈ r) ↔ (Here.included _s i a₀))) ∧ (Here.bijective _s b₀ r)))

theorem Runs.powers  {a b : Term B} {a₀ b₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    : Runs s depth ρ (Fml.powers  a b) (Here.powers  s a₀ b₀) :=
  (Runs.existsV fun _ =>
    (Runs.both (Runs.forallV fun _ =>
      (Runs.iff (Runs.has Read.here Read.here.wk) (Runs.included Read.here ha.wk.wk)))
     (Runs.bijective hb.wk Read.here)))

end IU1795.Forcing
end
