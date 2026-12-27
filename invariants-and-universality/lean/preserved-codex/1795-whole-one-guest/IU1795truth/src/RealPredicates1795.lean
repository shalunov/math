import PrimePredicates1795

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

def Fml.dedekind  (a : Term B) : Fml B :=
  (Fml.both (Fml.included a (Term.initial ℵ₀))
    (Fml.both (Fml.someIndex fun (q : ℚ) => (Fml.has (Term.tick (enumeration q)) a))
     (Fml.both (Fml.someIndex fun (q : ℚ) => (Fml.neg (Fml.has (Term.tick (enumeration q)) a)))
      (Fml.allIndex fun (q : ℚ) =>
       (Fml.iff (Fml.has (Term.tick (enumeration q)) a)
        (Fml.someIndex fun (w : ℚ) => (Fml.both (Fml.has (Term.tick (enumeration w)) a) (Fml.atom (q < w)))))))))

def Here.dedekind (_s : Scene M B)  (a₀ : S.{u}) : Prop :=
  ((Here.included _s a₀ (segment M ℵ₀)) ∧
    ((∃ (q : ℚ), ((_s.N.tick (enumeration q)) ∈ a₀)) ∧
     ((∃ (q : ℚ), (¬ ((_s.N.tick (enumeration q)) ∈ a₀))) ∧
      (∀ (q : ℚ), (((_s.N.tick (enumeration q)) ∈ a₀) ↔
        (∃ (w : ℚ), (((_s.N.tick (enumeration w)) ∈ a₀) ∧ ( (q < w)))))))))

theorem Runs.dedekind  {a : Term B} {a₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    : Runs s depth ρ (Fml.dedekind  a) (Here.dedekind s  a₀) :=
  (Runs.both (Runs.included ha (Read.initial ℵ₀))
    (Runs.both (Runs.someIndex fun (q : ℚ) => (Runs.has (Read.tick (enumeration q)) ha))
     (Runs.both (Runs.someIndex fun (q : ℚ) => (Runs.neg (Runs.has (Read.tick (enumeration q)) ha)))
      (Runs.allIndex fun (q : ℚ) =>
       (Runs.iff (Runs.has (Read.tick (enumeration q)) ha)
        (Runs.someIndex fun (w : ℚ) => (Runs.both (Runs.has (Read.tick (enumeration w)) ha) (Runs.atom (q < w)))))))))

def Fml.line  (X : Term B) : Fml B :=
  (Fml.forallV fun x => (Fml.iff (Fml.has x X) (Fml.dedekind x)))

def Here.line (_s : Scene M B)  (X₀ : S.{u}) : Prop :=
  (∀ x ∈ _s.V, ((x ∈ X₀) ↔ (Here.dedekind _s x)))

theorem Runs.line  {X : Term B} {X₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    : Runs s depth ρ (Fml.line  X) (Here.line s  X₀) :=
  (Runs.forallV fun _ => (Runs.iff (Runs.has Read.here hX.wk) (Runs.dedekind Read.here)))

def Fml.rationals  (X f : Term B) : Fml B :=
  (Fml.both (Fml.function (Term.initial ℵ₀) X f)
    (Fml.allIndex fun (q : ℚ) =>
     (Fml.allIn X fun x =>
      (Fml.imp (Fml.has (Term.pair (Term.tick (enumeration q)) x) f)
       (Fml.allIndex fun (w : ℚ) => (Fml.iff (Fml.has (Term.tick (enumeration w)) x) (Fml.atom (w < q))))))))

def Here.rationals (_s : Scene M B)  (X₀ f₀ : S.{u}) : Prop :=
  ((Here.function _s (segment M ℵ₀) X₀ f₀) ∧
    (∀ (q : ℚ), (∀ x ∈ X₀, (((pairSet (_s.N.tick (enumeration q)) x) ∈ f₀) →
       (∀ (w : ℚ), (((_s.N.tick (enumeration w)) ∈ x) ↔ ( (w < q))))))))

theorem Runs.rationals  {X f : Term B} {X₀ f₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hf : Read s depth ρ f f₀)
    : Runs s depth ρ (Fml.rationals  X f) (Here.rationals s  X₀ f₀) :=
  (Runs.both (Runs.function (Read.initial ℵ₀) hX hf)
    (Runs.allIndex fun (q : ℚ) =>
     (Runs.allIn hX fun _ =>
      (Runs.imp (Runs.has (Read.pair (Read.tick (enumeration q)) Read.here) hf.wk)
       (Runs.allIndex fun (w : ℚ) =>
        (Runs.iff (Runs.has (Read.tick (enumeration w)) Read.here) (Runs.atom (w < q))))))))

def Fml.ordering  (X l : Term B) : Fml B :=
  (Fml.allIn X fun x =>
    (Fml.allIn X fun y =>
     (Fml.iff (Fml.has (Term.pair x y) l) (Fml.someIn y fun i => (Fml.neg (Fml.has i x))))))

def Here.ordering (_s : Scene M B)  (X₀ l₀ : S.{u}) : Prop :=
  (∀ x ∈ X₀, (∀ y ∈ X₀, (((pairSet x y) ∈ l₀) ↔ (∃ i ∈ y, (¬ (i ∈ x))))))

theorem Runs.ordering  {X l : Term B} {X₀ l₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hl : Read s depth ρ l l₀)
    : Runs s depth ρ (Fml.ordering  X l) (Here.ordering s  X₀ l₀) :=
  (Runs.allIn hX fun _ =>
    (Runs.allIn hX.wk fun _ =>
     (Runs.iff (Runs.has (Read.pair Read.here.wk Read.here) hl.wk.wk)
      (Runs.someIn Read.here fun _ => (Runs.neg (Runs.has Read.here Read.here.wk.wk))))))

def Fml.suprema  (X l : Term B) : Fml B :=
  (Fml.forallV fun A =>
    (Fml.imp (Fml.included A X)
     (Fml.imp (Fml.someIn A fun _x => (Fml.atom True))
      (Fml.imp (Fml.someIn X fun b => (Fml.allIn A fun x => (Fml.neg (Fml.has (Term.pair b x) l))))
       (Fml.someIn X fun a =>
        (Fml.both (Fml.allIn A fun x => (Fml.neg (Fml.has (Term.pair a x) l)))
         (Fml.allIn X fun b =>
          (Fml.imp (Fml.allIn A fun x => (Fml.neg (Fml.has (Term.pair b x) l)))
           (Fml.neg (Fml.has (Term.pair b a) l))))))))))

def Here.suprema (_s : Scene M B)  (X₀ l₀ : S.{u}) : Prop :=
  (∀ A ∈ _s.V, ((Here.included _s A X₀) →
     ((∃ _x ∈ A, ( True)) →
      ((∃ b ∈ X₀, (∀ x ∈ A, (¬ ((pairSet b x) ∈ l₀)))) →
       (∃ a ∈ X₀, ((∀ x ∈ A, (¬ ((pairSet a x) ∈ l₀))) ∧
         (∀ b ∈ X₀, ((∀ x ∈ A, (¬ ((pairSet b x) ∈ l₀))) → (¬ ((pairSet b a) ∈ l₀))))))))))

theorem Runs.suprema  {X l : Term B} {X₀ l₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hl : Read s depth ρ l l₀)
    : Runs s depth ρ (Fml.suprema  X l) (Here.suprema s  X₀ l₀) :=
  (Runs.forallV fun _ =>
    (Runs.imp (Runs.included Read.here hX.wk)
     (Runs.imp (Runs.someIn Read.here fun _ => (Runs.atom True))
      (Runs.imp (Runs.someIn hX.wk fun _ =>
        (Runs.allIn Read.here.wk fun _ => (Runs.neg (Runs.has (Read.pair Read.here.wk Read.here) hl.wk.wk.wk))))
       (Runs.someIn hX.wk fun _ =>
        (Runs.both (Runs.allIn Read.here.wk fun _ => (Runs.neg (Runs.has (Read.pair Read.here.wk Read.here) hl.wk.wk.wk)))
         (Runs.allIn hX.wk.wk fun _ =>
          (Runs.imp (Runs.allIn Read.here.wk.wk fun _ => (Runs.neg (Runs.has (Read.pair Read.here.wk Read.here) hl.wk.wk.wk.wk)))
           (Runs.neg (Runs.has (Read.pair Read.here Read.here.wk) hl.wk.wk.wk))))))))))

def Fml.boxRead (F : ℝ → ℝ → ℝ) (x y z : Term B) : Fml B :=
  (Fml.allIndex fun (q : ℚ) =>
    (Fml.iff (Fml.has (Term.tick (enumeration q)) z)
     (Fml.someIndex fun (a : ℚ) =>
      (Fml.someIndex fun (b : ℚ) =>
       (Fml.someIndex fun (d : ℚ) =>
        (Fml.someIndex fun (e : ℚ) =>
         (Fml.both (Fml.has (Term.tick (enumeration a)) x)
          (Fml.both (Fml.neg (Fml.has (Term.tick (enumeration b)) x))
           (Fml.both (Fml.has (Term.tick (enumeration d)) y)
            (Fml.both (Fml.neg (Fml.has (Term.tick (enumeration e)) y)) (Fml.atom (Scalar.Test F a b d e q))))))))))))

def Here.boxRead (_s : Scene M B) (F : ℝ → ℝ → ℝ) (x₀ y₀ z₀ : S.{u}) : Prop :=
  (∀ (q : ℚ), (((_s.N.tick (enumeration q)) ∈ z₀) ↔
     (∃ (a : ℚ), (∃ (b : ℚ), (∃ (d : ℚ), (∃ (e : ℚ), (((_s.N.tick (enumeration a)) ∈ x₀) ∧
          ((¬ ((_s.N.tick (enumeration b)) ∈ x₀)) ∧
           (((_s.N.tick (enumeration d)) ∈ y₀) ∧
            ((¬ ((_s.N.tick (enumeration e)) ∈ y₀)) ∧ ( (Scalar.Test F a b d e q))))))))))))

theorem Runs.boxRead (F : ℝ → ℝ → ℝ) {x y z : Term B} {x₀ y₀ z₀ : S.{u}}
    (hx : Read s depth ρ x x₀)
    (hy : Read s depth ρ y y₀)
    (hz : Read s depth ρ z z₀)
    : Runs s depth ρ (Fml.boxRead F x y z) (Here.boxRead s F x₀ y₀ z₀) :=
  (Runs.allIndex fun (q : ℚ) =>
    (Runs.iff (Runs.has (Read.tick (enumeration q)) hz)
     (Runs.someIndex fun (a : ℚ) =>
      (Runs.someIndex fun (b : ℚ) =>
       (Runs.someIndex fun (d : ℚ) =>
        (Runs.someIndex fun (e : ℚ) =>
         (Runs.both (Runs.has (Read.tick (enumeration a)) hx)
          (Runs.both (Runs.neg (Runs.has (Read.tick (enumeration b)) hx))
           (Runs.both (Runs.has (Read.tick (enumeration d)) hy)
            (Runs.both (Runs.neg (Runs.has (Read.tick (enumeration e)) hy)) (Runs.atom (Scalar.Test F a b d e q))))))))))))

def Fml.realOp (F : ℝ → ℝ → ℝ) (X f : Term B) : Fml B :=
  (Fml.both (Fml.squareFn X X f)
    (Fml.allIn X fun x =>
     (Fml.allIn X fun y => (Fml.allIn X fun z => (Fml.imp (Fml.op f x y z) (Fml.boxRead F x y z))))))

def Here.realOp (_s : Scene M B) (F : ℝ → ℝ → ℝ) (X₀ f₀ : S.{u}) : Prop :=
  ((Here.squareFn _s X₀ X₀ f₀) ∧
    (∀ x ∈ X₀, (∀ y ∈ X₀, (∀ z ∈ X₀, ((Here.op _s f₀ x y z) → (Here.boxRead _s F x y z))))))

theorem Runs.realOp (F : ℝ → ℝ → ℝ) {X f : Term B} {X₀ f₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hf : Read s depth ρ f f₀)
    : Runs s depth ρ (Fml.realOp F X f) (Here.realOp s F X₀ f₀) :=
  (Runs.both (Runs.squareFn hX hX hf)
    (Runs.allIn hX fun _ =>
     (Runs.allIn hX.wk fun _ =>
      (Runs.allIn hX.wk.wk fun _ =>
       (Runs.imp (Runs.op hf.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here)
        (Runs.boxRead F Read.here.wk.wk Read.here.wk Read.here))))))

def Fml.field  (X l f a b p : Term B) : Fml B :=
  (Fml.both (Fml.line X)
    (Fml.both (Fml.rationals X f)
     (Fml.both (Fml.ordering X l)
      (Fml.both (Fml.suprema X l)
       (Fml.both (Fml.realOp (fun x y => x + y) X a)
        (Fml.both (Fml.realOp (fun x y => x * y) X b) (Fml.realOp powPositive X p)))))))

def Here.field (_s : Scene M B)  (X₀ l₀ f₀ a₀ b₀ p₀ : S.{u}) : Prop :=
  ((Here.line _s X₀) ∧
    ((Here.rationals _s X₀ f₀) ∧
     ((Here.ordering _s X₀ l₀) ∧
      ((Here.suprema _s X₀ l₀) ∧
       ((Here.realOp _s (fun x y => x + y) X₀ a₀) ∧
        ((Here.realOp _s (fun x y => x * y) X₀ b₀) ∧ (Here.realOp _s powPositive X₀ p₀)))))))

theorem Runs.field  {X l f a b p : Term B} {X₀ l₀ f₀ a₀ b₀ p₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hl : Read s depth ρ l l₀)
    (hf : Read s depth ρ f f₀)
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hp : Read s depth ρ p p₀)
    : Runs s depth ρ (Fml.field  X l f a b p) (Here.field s  X₀ l₀ f₀ a₀ b₀ p₀) :=
  (Runs.both (Runs.line hX)
    (Runs.both (Runs.rationals hX hf)
     (Runs.both (Runs.ordering hX hl)
      (Runs.both (Runs.suprema hX hl)
       (Runs.both (Runs.realOp (fun x y => x + y) hX ha)
        (Runs.both (Runs.realOp (fun x y => x * y) hX hb) (Runs.realOp powPositive hX hp)))))))

end IU1795.Forcing
end
