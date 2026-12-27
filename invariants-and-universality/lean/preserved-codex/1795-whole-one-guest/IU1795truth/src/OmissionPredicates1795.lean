import MetricReading1795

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

def Fml.embedding  (X m o Y l r f : Term B) : Fml B :=
  (Fml.both (Fml.inject X Y f)
    (Fml.both (Fml.forallV fun x =>
      (Fml.forallV fun y =>
       (Fml.forallV fun z =>
        (Fml.forallV fun i =>
         (Fml.forallV fun j =>
          (Fml.forallV fun k =>
           (Fml.imp (Fml.op m x y z)
            (Fml.imp (Fml.has (Term.pair x i) f)
             (Fml.imp (Fml.has (Term.pair y j) f) (Fml.imp (Fml.has (Term.pair z k) f) (Fml.op l i j k)))))))))))
     (Fml.both (Fml.allIn r fun u =>
       (Fml.someIn o fun w =>
        (Fml.allIn X fun x =>
         (Fml.forallV fun y => (Fml.imp (Fml.has (Term.pair x y) f) (Fml.iff (Fml.has x w) (Fml.has y u)))))))
      (Fml.allIn o fun w =>
       (Fml.someIn r fun u =>
        (Fml.allIn X fun x =>
         (Fml.forallV fun y => (Fml.imp (Fml.has (Term.pair x y) f) (Fml.iff (Fml.has x w) (Fml.has y u))))))))))

def Here.embedding  (_s : Scene M B) (X₀ m₀ o₀ Y₀ l₀ r₀ f₀ : S.{u}) : Prop :=
  ((Here.inject _s X₀ Y₀ f₀) ∧
    ((∀ x ∈ _s.V, (∀ y ∈ _s.V, (∀ z ∈ _s.V, (∀ i ∈ _s.V, (∀ j ∈ _s.V, (∀ k ∈ _s.V, ((Here.op _s m₀ x y z) →
            (((pairSet x i) ∈ f₀) → (((pairSet y j) ∈ f₀) → (((pairSet z k) ∈ f₀) → (Here.op _s l₀ i j k))))))))))) ∧
     ((∀ u ∈ r₀, (∃ w ∈ o₀, (∀ x ∈ X₀, (∀ y ∈ _s.V, (((pairSet x y) ∈ f₀) → ((x ∈ w) ↔ (y ∈ u))))))) ∧
      (∀ w ∈ o₀, (∃ u ∈ r₀, (∀ x ∈ X₀, (∀ y ∈ _s.V, (((pairSet x y) ∈ f₀) → ((x ∈ w) ↔ (y ∈ u))))))))))

theorem Runs.embedding  {X m o Y l r f : Term B} {X₀ m₀ o₀ Y₀ l₀ r₀ f₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hm : Read s depth ρ m m₀)
    (ho : Read s depth ρ o o₀)
    (hY : Read s depth ρ Y Y₀)
    (hl : Read s depth ρ l l₀)
    (hr : Read s depth ρ r r₀)
    (hf : Read s depth ρ f f₀)
    : Runs s depth ρ (Fml.embedding  X m o Y l r f) (Here.embedding  s X₀ m₀ o₀ Y₀ l₀ r₀ f₀) :=
  (Runs.both (Runs.inject hX hY hf)
    (Runs.both (Runs.forallV fun _ =>
      (Runs.forallV fun _ =>
       (Runs.forallV fun _ =>
        (Runs.forallV fun _ =>
         (Runs.forallV fun _ =>
          (Runs.forallV fun _ =>
           (Runs.imp (Runs.op hm.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk.wk.wk)
            (Runs.imp (Runs.has (Read.pair Read.here.wk.wk.wk.wk.wk Read.here.wk.wk) hf.wk.wk.wk.wk.wk.wk)
             (Runs.imp (Runs.has (Read.pair Read.here.wk.wk.wk.wk Read.here.wk) hf.wk.wk.wk.wk.wk.wk)
              (Runs.imp (Runs.has (Read.pair Read.here.wk.wk.wk Read.here) hf.wk.wk.wk.wk.wk.wk)
               (Runs.op hl.wk.wk.wk.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here)))))))))))
     (Runs.both (Runs.allIn hr fun _ =>
       (Runs.someIn ho.wk fun _ =>
        (Runs.allIn hX.wk.wk fun _ =>
         (Runs.forallV fun _ =>
          (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here) hf.wk.wk.wk.wk)
           (Runs.iff (Runs.has Read.here.wk Read.here.wk.wk) (Runs.has Read.here Read.here.wk.wk.wk)))))))
      (Runs.allIn ho fun _ =>
       (Runs.someIn hr.wk fun _ =>
        (Runs.allIn hX.wk.wk fun _ =>
         (Runs.forallV fun _ =>
          (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here) hf.wk.wk.wk.wk)
           (Runs.iff (Runs.has Read.here.wk Read.here.wk.wk.wk) (Runs.has Read.here Read.here.wk.wk))))))))))

def Fml.omits  (T X m o : Term B) : Fml B :=
  (Fml.allIn T fun z =>
    (Fml.forallV fun Y =>
     (Fml.forallV fun a =>
      (Fml.forallV fun l =>
       (Fml.forallV fun r =>
        (Fml.forallV fun u =>
         (Fml.forallV fun w =>
          (Fml.imp (Fml.row z Y a l r u w) (Fml.forallV fun f => (Fml.neg (Fml.embedding X m o Y l u f)))))))))))

def Here.omits  (_s : Scene M B) (T₀ X₀ m₀ o₀ : S.{u}) : Prop :=
  (∀ z ∈ T₀, (∀ Y ∈ _s.V, (∀ a ∈ _s.V, (∀ l ∈ _s.V, (∀ r ∈ _s.V, (∀ u ∈ _s.V, (∀ w ∈ _s.V, ((Here.row _s z Y a l r u w) → (∀ f ∈ _s.V, (¬ (Here.embedding _s X₀ m₀ o₀ Y l u f)))))))))))

theorem Runs.omits  {T X m o : Term B} {T₀ X₀ m₀ o₀ : S.{u}}
    (hT : Read s depth ρ T T₀)
    (hX : Read s depth ρ X X₀)
    (hm : Read s depth ρ m m₀)
    (ho : Read s depth ρ o o₀)
    : Runs s depth ρ (Fml.omits  T X m o) (Here.omits  s T₀ X₀ m₀ o₀) :=
  (Runs.allIn hT fun _ =>
    (Runs.forallV fun _ =>
     (Runs.forallV fun _ =>
      (Runs.forallV fun _ =>
       (Runs.forallV fun _ =>
        (Runs.forallV fun _ =>
         (Runs.forallV fun _ =>
          (Runs.imp (Runs.row Read.here.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk
            Read.here.wk.wk.wk
            Read.here.wk.wk
            Read.here.wk
            Read.here)
           (Runs.forallV fun _ =>
            (Runs.neg (Runs.embedding hX.wk.wk.wk.wk.wk.wk.wk.wk
              hm.wk.wk.wk.wk.wk.wk.wk.wk
              ho.wk.wk.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk
              Read.here.wk.wk
              Read.here)))))))))))

def Fml.cauchy  (O X D Z f : Term B) : Fml B :=
  (Fml.allIn O fun k =>
    (Fml.someIn O fun t =>
     (Fml.allIn O fun i =>
      (Fml.imp (Fml.has t i)
       (Fml.allIn O fun j =>
        (Fml.imp (Fml.has t j)
         (Fml.someIn X fun a =>
          (Fml.both (Fml.has (Term.pair i a) f)
           (Fml.someIn X fun b =>
            (Fml.both (Fml.has (Term.pair j b) f) (Fml.less D Z a b (Term.pair (Term.tick 1) k))))))))))))

def Here.cauchy  (_s : Scene M B) (O₀ X₀ D₀ Z₀ f₀ : S.{u}) : Prop :=
  (∀ k ∈ O₀, (∃ t ∈ O₀, (∀ i ∈ O₀, ((t ∈ i) →
       (∀ j ∈ O₀, ((t ∈ j) →
         (∃ a ∈ X₀, (((pairSet i a) ∈ f₀) ∧
           (∃ b ∈ X₀, (((pairSet j b) ∈ f₀) ∧ (Here.less _s D₀ Z₀ a b (pairSet (_s.N.tick 1) k))))))))))))

theorem Runs.cauchy  {O X D Z f : Term B} {O₀ X₀ D₀ Z₀ f₀ : S.{u}}
    (hO : Read s depth ρ O O₀)
    (hX : Read s depth ρ X X₀)
    (hD : Read s depth ρ D D₀)
    (hZ : Read s depth ρ Z Z₀)
    (hf : Read s depth ρ f f₀)
    : Runs s depth ρ (Fml.cauchy  O X D Z f) (Here.cauchy  s O₀ X₀ D₀ Z₀ f₀) :=
  (Runs.allIn hO fun _ =>
    (Runs.someIn hO.wk fun _ =>
     (Runs.allIn hO.wk.wk fun _ =>
      (Runs.imp (Runs.has Read.here.wk Read.here)
       (Runs.allIn hO.wk.wk.wk fun _ =>
        (Runs.imp (Runs.has Read.here.wk.wk Read.here)
         (Runs.someIn hX.wk.wk.wk.wk fun _ =>
          (Runs.both (Runs.has (Read.pair Read.here.wk.wk Read.here) hf.wk.wk.wk.wk.wk)
           (Runs.someIn hX.wk.wk.wk.wk.wk fun _ =>
            (Runs.both (Runs.has (Read.pair Read.here.wk.wk Read.here) hf.wk.wk.wk.wk.wk.wk)
             (Runs.less hD.wk.wk.wk.wk.wk.wk
              hZ.wk.wk.wk.wk.wk.wk
              Read.here.wk
              Read.here
              (Read.pair (Read.tick 1) Read.here.wk.wk.wk.wk.wk))))))))))))

def Fml.complete  (X D Z : Term B) : Fml B :=
  (Fml.forallV fun f =>
    (Fml.imp (Fml.function (Term.initial ℵ₀) X f)
     (Fml.imp (Fml.cauchy (Term.initial ℵ₀) X D Z f)
      (Fml.someIn X fun a =>
       (Fml.allIndex fun (n : ℕ) =>
        (Fml.allIndex fun (k : ℕ) =>
         (Fml.imp (Fml.atom (0 < n))
          (Fml.someIn (Term.initial ℵ₀) fun t =>
           (Fml.allIn (Term.initial ℵ₀) fun i =>
            (Fml.imp (Fml.has t i)
             (Fml.forallV fun y =>
              (Fml.imp (Fml.has (Term.pair i y) f) (Fml.less D Z a y (Term.pair (Term.tick n) (Term.tick k)))))))))))))))

def Here.complete  (_s : Scene M B) (X₀ D₀ Z₀ : S.{u}) : Prop :=
  (∀ f ∈ _s.V, ((Here.function _s (segment M ℵ₀) X₀ f) →
     ((Here.cauchy _s (segment M ℵ₀) X₀ D₀ Z₀ f) →
      (∃ a ∈ X₀, (∀ (n : ℕ), (∀ (k : ℕ), (( (0 < n)) →
          (∃ t ∈ (segment M ℵ₀), (∀ i ∈ (segment M ℵ₀), ((t ∈ i) →
             (∀ y ∈ _s.V, (((pairSet i y) ∈ f) → (Here.less _s D₀ Z₀ a y (pairSet (_s.N.tick n) (_s.N.tick k)))))))))))))))

theorem Runs.complete  {X D Z : Term B} {X₀ D₀ Z₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hD : Read s depth ρ D D₀)
    (hZ : Read s depth ρ Z Z₀)
    : Runs s depth ρ (Fml.complete  X D Z) (Here.complete  s X₀ D₀ Z₀) :=
  (Runs.forallV fun _ =>
    (Runs.imp (Runs.function (Read.initial ℵ₀) hX.wk Read.here)
     (Runs.imp (Runs.cauchy (Read.initial ℵ₀) hX.wk hD.wk hZ.wk Read.here)
      (Runs.someIn hX.wk fun _ =>
       (Runs.allIndex fun (n : ℕ) =>
        (Runs.allIndex fun (k : ℕ) =>
         (Runs.imp (Runs.atom (0 < n))
          (Runs.someIn (Read.initial ℵ₀) fun _ =>
           (Runs.allIn (Read.initial ℵ₀) fun _ =>
            (Runs.imp (Runs.has Read.here.wk Read.here)
             (Runs.forallV fun _ =>
              (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here) Read.here.wk.wk.wk.wk)
               (Runs.less hD.wk.wk.wk.wk.wk
                hZ.wk.wk.wk.wk.wk
                Read.here.wk.wk.wk
                Read.here
                (Read.pair (Read.tick n) (Read.tick k)))))))))))))))

def Fml.translation  (e m D : Term B) : Fml B :=
  (Fml.both (Fml.forallV fun x =>
     (Fml.forallV fun y => (Fml.forallV fun z => (Fml.imp (Fml.op m x y z) (Fml.op m y x z)))))
    (Fml.forallV fun x =>
     (Fml.forallV fun y =>
      (Fml.forallV fun z =>
       (Fml.imp (Fml.op m x y z) (Fml.forallV fun b => (Fml.imp (Fml.op D e y b) (Fml.op D x z b))))))))

def Here.translation  (_s : Scene M B) (e₀ m₀ D₀ : S.{u}) : Prop :=
  ((∀ x ∈ _s.V, (∀ y ∈ _s.V, (∀ z ∈ _s.V, ((Here.op _s m₀ x y z) → (Here.op _s m₀ y x z))))) ∧
    (∀ x ∈ _s.V, (∀ y ∈ _s.V, (∀ z ∈ _s.V, ((Here.op _s m₀ x y z) → (∀ b ∈ _s.V, ((Here.op _s D₀ e₀ y b) → (Here.op _s D₀ x z b))))))))

theorem Runs.translation  {e m D : Term B} {e₀ m₀ D₀ : S.{u}}
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hD : Read s depth ρ D D₀)
    : Runs s depth ρ (Fml.translation  e m D) (Here.translation  s e₀ m₀ D₀) :=
  (Runs.both (Runs.forallV fun _ =>
     (Runs.forallV fun _ =>
      (Runs.forallV fun _ =>
       (Runs.imp (Runs.op hm.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here)
        (Runs.op hm.wk.wk.wk Read.here.wk Read.here.wk.wk Read.here)))))
    (Runs.forallV fun _ =>
     (Runs.forallV fun _ =>
      (Runs.forallV fun _ =>
       (Runs.imp (Runs.op hm.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here)
        (Runs.forallV fun _ =>
         (Runs.imp (Runs.op hD.wk.wk.wk.wk he.wk.wk.wk.wk Read.here.wk.wk Read.here)
          (Runs.op hD.wk.wk.wk.wk Read.here.wk.wk.wk Read.here.wk Read.here))))))))

def Fml.guest  (T K X e m r o D Z : Term B) : Fml B :=
  (Fml.both (Fml.group X e m r o)
    (Fml.both (Fml.compatible X o D Z)
     (Fml.both (Fml.translation e m D)
      (Fml.both (Fml.complete X D Z)
       (Fml.both (Fml.weightLE o K) (Fml.both (Fml.densityLE X o K) (Fml.omits T X m o)))))))

def Here.guest  (_s : Scene M B) (T₀ K₀ X₀ e₀ m₀ r₀ o₀ D₀ Z₀ : S.{u}) : Prop :=
  ((Here.group _s X₀ e₀ m₀ r₀ o₀) ∧
    ((Here.compatible _s X₀ o₀ D₀ Z₀) ∧
     ((Here.translation _s e₀ m₀ D₀) ∧
      ((Here.complete _s X₀ D₀ Z₀) ∧
       ((Here.weightLE _s o₀ K₀) ∧ ((Here.densityLE _s X₀ o₀ K₀) ∧ (Here.omits _s T₀ X₀ m₀ o₀)))))))

theorem Runs.guest  {T K X e m r o D Z : Term B} {T₀ K₀ X₀ e₀ m₀ r₀ o₀ D₀ Z₀ : S.{u}}
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (ho : Read s depth ρ o o₀)
    (hD : Read s depth ρ D D₀)
    (hZ : Read s depth ρ Z Z₀)
    : Runs s depth ρ (Fml.guest  T K X e m r o D Z) (Here.guest  s T₀ K₀ X₀ e₀ m₀ r₀ o₀ D₀ Z₀) :=
  (Runs.both (Runs.group hX he hm hr ho)
    (Runs.both (Runs.compatible hX ho hD hZ)
     (Runs.both (Runs.translation he hm hD)
      (Runs.both (Runs.complete hX hD hZ)
       (Runs.both (Runs.weightLE ho hK) (Runs.both (Runs.densityLE hX ho hK) (Runs.omits hT hX hm ho)))))))

end IU1795.Forcing
end
