import GroupPredicates1795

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

def Fml.less  (D Z x y q : Term B) : Fml B :=
  (Fml.someIn Z fun b => (Fml.both (Fml.op D x y b) (Fml.has q b)))

def Here.less  (_s : Scene M B) (D₀ Z₀ x₀ y₀ q₀ : S.{u}) : Prop :=
  (∃ b ∈ Z₀, ((Here.op _s D₀ x₀ y₀ b) ∧ (q₀ ∈ b)))

theorem Runs.less  {D Z x y q : Term B} {D₀ Z₀ x₀ y₀ q₀ : S.{u}}
    (hD : Read s depth ρ D D₀)
    (hZ : Read s depth ρ Z Z₀)
    (hx : Read s depth ρ x x₀)
    (hy : Read s depth ρ y y₀)
    (hq : Read s depth ρ q q₀)
    : Runs s depth ρ (Fml.less  D Z x y q) (Here.less  s D₀ Z₀ x₀ y₀ q₀) :=
  (Runs.someIn hZ fun _ =>
    (Runs.both (Runs.op hD.wk hx.wk hy.wk Read.here) (Runs.has hq.wk Read.here)))

def Fml.cut  (b : Term B) : Fml B :=
  (Fml.both (Fml.allIn b fun a =>
     (Fml.someIndex fun (n : ℕ) =>
      (Fml.someIndex fun (k : ℕ) =>
       (Fml.both (Fml.atom (0 < n)) (Fml.equal a (Term.pair (Term.tick n) (Term.tick k)))))))
    (Fml.both (Fml.someIn b fun _a => (Fml.atom True))
     (Fml.both (Fml.allIndex fun (n : ℕ) =>
       (Fml.allIndex fun (k : ℕ) =>
        (Fml.allIndex fun (l : ℕ) =>
         (Fml.allIndex fun (j : ℕ) =>
          (Fml.imp (Fml.atom (0 < l))
           (Fml.imp (Fml.atom (n * 2^j ≤ l * 2^k))
            (Fml.imp (Fml.has (Term.pair (Term.tick n) (Term.tick k)) b)
             (Fml.has (Term.pair (Term.tick l) (Term.tick j)) b))))))))
      (Fml.allIndex fun (n : ℕ) =>
       (Fml.allIndex fun (k : ℕ) =>
        (Fml.imp (Fml.has (Term.pair (Term.tick n) (Term.tick k)) b)
         (Fml.someIndex fun (l : ℕ) =>
          (Fml.someIndex fun (j : ℕ) =>
           (Fml.both (Fml.atom (0 < l))
            (Fml.both (Fml.atom (l * 2^k < n * 2^j)) (Fml.has (Term.pair (Term.tick l) (Term.tick j)) b)))))))))))

def Here.cut  (_s : Scene M B) (b₀ : S.{u}) : Prop :=
  ((∀ a ∈ b₀, (∃ (n : ℕ), (∃ (k : ℕ), (( (0 < n)) ∧ (PSet.Equiv a (pairSet (_s.N.tick n) (_s.N.tick k))))))) ∧
    ((∃ _a ∈ b₀, ( True)) ∧
     ((∀ (n : ℕ), (∀ (k : ℕ), (∀ (l : ℕ), (∀ (j : ℕ), (( (0 < l)) →
           (( (n * 2^j ≤ l * 2^k)) →
            (((pairSet (_s.N.tick n) (_s.N.tick k)) ∈ b₀) → ((pairSet (_s.N.tick l) (_s.N.tick j)) ∈ b₀)))))))) ∧
      (∀ (n : ℕ), (∀ (k : ℕ), (((pairSet (_s.N.tick n) (_s.N.tick k)) ∈ b₀) →
         (∃ (l : ℕ), (∃ (j : ℕ), (( (0 < l)) ∧ (( (l * 2^k < n * 2^j)) ∧ ((pairSet (_s.N.tick l) (_s.N.tick j)) ∈ b₀)))))))))))

theorem Runs.cut  {b : Term B} {b₀ : S.{u}}
    (hb : Read s depth ρ b b₀)
    : Runs s depth ρ (Fml.cut  b) (Here.cut  s b₀) :=
  (Runs.both (Runs.allIn hb fun _ =>
     (Runs.someIndex fun (n : ℕ) =>
      (Runs.someIndex fun (k : ℕ) =>
       (Runs.both (Runs.atom (0 < n)) (Runs.equal Read.here (Read.pair (Read.tick n) (Read.tick k)))))))
    (Runs.both (Runs.someIn hb fun _ => (Runs.atom True))
     (Runs.both (Runs.allIndex fun (n : ℕ) =>
       (Runs.allIndex fun (k : ℕ) =>
        (Runs.allIndex fun (l : ℕ) =>
         (Runs.allIndex fun (j : ℕ) =>
          (Runs.imp (Runs.atom (0 < l))
           (Runs.imp (Runs.atom (n * 2^j ≤ l * 2^k))
            (Runs.imp (Runs.has (Read.pair (Read.tick n) (Read.tick k)) hb)
             (Runs.has (Read.pair (Read.tick l) (Read.tick j)) hb))))))))
      (Runs.allIndex fun (n : ℕ) =>
       (Runs.allIndex fun (k : ℕ) =>
        (Runs.imp (Runs.has (Read.pair (Read.tick n) (Read.tick k)) hb)
         (Runs.someIndex fun (l : ℕ) =>
          (Runs.someIndex fun (j : ℕ) =>
           (Runs.both (Runs.atom (0 < l))
            (Runs.both (Runs.atom (l * 2^k < n * 2^j)) (Runs.has (Read.pair (Read.tick l) (Read.tick j)) hb)))))))))))

def Fml.distance  (X D Z : Term B) : Fml B :=
  (Fml.both (Fml.squareFn X Z D)
    (Fml.both (Fml.forallV fun x =>
      (Fml.forallV fun y => (Fml.forallV fun b => (Fml.imp (Fml.op D x y b) (Fml.cut b)))))
     (Fml.both (Fml.allIn X fun x =>
       (Fml.allIn X fun y =>
        (Fml.iff (Fml.equal x y)
         (Fml.allIndex fun (n : ℕ) =>
          (Fml.allIndex fun (k : ℕ) =>
           (Fml.imp (Fml.atom (0 < n)) (Fml.less D Z x y (Term.pair (Term.tick n) (Term.tick k)))))))))
      (Fml.both (Fml.forallV fun x =>
        (Fml.forallV fun y => (Fml.forallV fun b => (Fml.imp (Fml.op D x y b) (Fml.op D y x b)))))
       (Fml.forallV fun x =>
        (Fml.forallV fun y =>
         (Fml.forallV fun w =>
          (Fml.allIndex fun (n : ℕ) =>
           (Fml.allIndex fun (k : ℕ) =>
            (Fml.allIndex fun (l : ℕ) =>
             (Fml.allIndex fun (j : ℕ) =>
              (Fml.imp (Fml.atom (0 < n))
               (Fml.imp (Fml.atom (0 < l))
                (Fml.imp (Fml.less D Z x y (Term.pair (Term.tick n) (Term.tick k)))
                 (Fml.imp (Fml.less D Z y w (Term.pair (Term.tick l) (Term.tick j)))
                  (Fml.less D Z x w (Term.pair (Term.tick (n * 2^j + l * 2^k)) (Term.tick (k+j)))))))))))))))))))

def Here.distance  (_s : Scene M B) (X₀ D₀ Z₀ : S.{u}) : Prop :=
  ((Here.squareFn _s X₀ Z₀ D₀) ∧
    ((∀ x ∈ _s.V, (∀ y ∈ _s.V, (∀ b ∈ _s.V, ((Here.op _s D₀ x y b) → (Here.cut _s b))))) ∧
     ((∀ x ∈ X₀, (∀ y ∈ X₀, ((PSet.Equiv x y) ↔
         (∀ (n : ℕ), (∀ (k : ℕ), (( (0 < n)) → (Here.less _s D₀ Z₀ x y (pairSet (_s.N.tick n) (_s.N.tick k))))))))) ∧
      ((∀ x ∈ _s.V, (∀ y ∈ _s.V, (∀ b ∈ _s.V, ((Here.op _s D₀ x y b) → (Here.op _s D₀ y x b))))) ∧
       (∀ x ∈ _s.V, (∀ y ∈ _s.V, (∀ w ∈ _s.V, (∀ (n : ℕ), (∀ (k : ℕ), (∀ (l : ℕ), (∀ (j : ℕ), (( (0 < n)) →
               (( (0 < l)) →
                ((Here.less _s D₀ Z₀ x y (pairSet (_s.N.tick n) (_s.N.tick k))) →
                 ((Here.less _s D₀ Z₀ y w (pairSet (_s.N.tick l) (_s.N.tick j))) →
                  (Here.less _s D₀ Z₀ x w (pairSet (_s.N.tick (n * 2^j + l * 2^k)) (_s.N.tick (k+j)))))))))))))))))))

theorem Runs.distance  {X D Z : Term B} {X₀ D₀ Z₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hD : Read s depth ρ D D₀)
    (hZ : Read s depth ρ Z Z₀)
    : Runs s depth ρ (Fml.distance  X D Z) (Here.distance  s X₀ D₀ Z₀) :=
  (Runs.both (Runs.squareFn hX hZ hD)
    (Runs.both (Runs.forallV fun _ =>
      (Runs.forallV fun _ =>
       (Runs.forallV fun _ =>
        (Runs.imp (Runs.op hD.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here) (Runs.cut Read.here)))))
     (Runs.both (Runs.allIn hX fun _ =>
       (Runs.allIn hX.wk fun _ =>
        (Runs.iff (Runs.equal Read.here.wk Read.here)
         (Runs.allIndex fun (n : ℕ) =>
          (Runs.allIndex fun (k : ℕ) =>
           (Runs.imp (Runs.atom (0 < n))
            (Runs.less hD.wk.wk hZ.wk.wk Read.here.wk Read.here (Read.pair (Read.tick n) (Read.tick k)))))))))
      (Runs.both (Runs.forallV fun _ =>
        (Runs.forallV fun _ =>
         (Runs.forallV fun _ =>
          (Runs.imp (Runs.op hD.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here)
           (Runs.op hD.wk.wk.wk Read.here.wk Read.here.wk.wk Read.here)))))
       (Runs.forallV fun _ =>
        (Runs.forallV fun _ =>
         (Runs.forallV fun _ =>
          (Runs.allIndex fun (n : ℕ) =>
           (Runs.allIndex fun (k : ℕ) =>
            (Runs.allIndex fun (l : ℕ) =>
             (Runs.allIndex fun (j : ℕ) =>
              (Runs.imp (Runs.atom (0 < n))
               (Runs.imp (Runs.atom (0 < l))
                (Runs.imp (Runs.less hD.wk.wk.wk hZ.wk.wk.wk Read.here.wk.wk Read.here.wk (Read.pair (Read.tick n) (Read.tick k)))
                 (Runs.imp (Runs.less hD.wk.wk.wk hZ.wk.wk.wk Read.here.wk Read.here (Read.pair (Read.tick l) (Read.tick j)))
                  (Runs.less hD.wk.wk.wk
                   hZ.wk.wk.wk
                   Read.here.wk.wk
                   Read.here
                   (Read.pair (Read.tick (n * 2^j + l * 2^k)) (Read.tick (k+j)))))))))))))))))))

def Fml.compatible  (X o D Z : Term B) : Fml B :=
  (Fml.both (Fml.distance X D Z)
    (Fml.both (Fml.allIn X fun x =>
      (Fml.allIndex fun (n : ℕ) =>
       (Fml.allIndex fun (k : ℕ) =>
        (Fml.imp (Fml.atom (0 < n))
         (Fml.someIn o fun a =>
          (Fml.forallV fun y =>
           (Fml.iff (Fml.has y a)
            (Fml.both (Fml.has y X) (Fml.less D Z x y (Term.pair (Term.tick n) (Term.tick k)))))))))))
     (Fml.allIn o fun a =>
      (Fml.allIn a fun x =>
       (Fml.someIndex fun (n : ℕ) =>
        (Fml.someIndex fun (k : ℕ) =>
         (Fml.both (Fml.atom (0 < n))
          (Fml.allIn X fun y =>
           (Fml.imp (Fml.less D Z x y (Term.pair (Term.tick n) (Term.tick k))) (Fml.has y a))))))))))

def Here.compatible  (_s : Scene M B) (X₀ o₀ D₀ Z₀ : S.{u}) : Prop :=
  ((Here.distance _s X₀ D₀ Z₀) ∧
    ((∀ x ∈ X₀, (∀ (n : ℕ), (∀ (k : ℕ), (( (0 < n)) →
         (∃ a ∈ o₀, (∀ y ∈ _s.V, ((y ∈ a) ↔ ((y ∈ X₀) ∧ (Here.less _s D₀ Z₀ x y (pairSet (_s.N.tick n) (_s.N.tick k))))))))))) ∧
     (∀ a ∈ o₀, (∀ x ∈ a, (∃ (n : ℕ), (∃ (k : ℕ), (( (0 < n)) ∧
          (∀ y ∈ X₀, ((Here.less _s D₀ Z₀ x y (pairSet (_s.N.tick n) (_s.N.tick k))) → (y ∈ a))))))))))

theorem Runs.compatible  {X o D Z : Term B} {X₀ o₀ D₀ Z₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (ho : Read s depth ρ o o₀)
    (hD : Read s depth ρ D D₀)
    (hZ : Read s depth ρ Z Z₀)
    : Runs s depth ρ (Fml.compatible  X o D Z) (Here.compatible  s X₀ o₀ D₀ Z₀) :=
  (Runs.both (Runs.distance hX hD hZ)
    (Runs.both (Runs.allIn hX fun _ =>
      (Runs.allIndex fun (n : ℕ) =>
       (Runs.allIndex fun (k : ℕ) =>
        (Runs.imp (Runs.atom (0 < n))
         (Runs.someIn ho.wk fun _ =>
          (Runs.forallV fun _ =>
           (Runs.iff (Runs.has Read.here Read.here.wk)
            (Runs.both (Runs.has Read.here hX.wk.wk.wk)
             (Runs.less hD.wk.wk.wk hZ.wk.wk.wk Read.here.wk.wk Read.here (Read.pair (Read.tick n) (Read.tick k)))))))))))
     (Runs.allIn ho fun _ =>
      (Runs.allIn Read.here fun _ =>
       (Runs.someIndex fun (n : ℕ) =>
        (Runs.someIndex fun (k : ℕ) =>
         (Runs.both (Runs.atom (0 < n))
          (Runs.allIn hX.wk.wk fun _ =>
           (Runs.imp (Runs.less hD.wk.wk.wk hZ.wk.wk.wk Read.here.wk Read.here (Read.pair (Read.tick n) (Read.tick k)))
            (Runs.has Read.here Read.here.wk.wk))))))))))

def Fml.optionHost  (X e m r o a : Term B) : Fml B :=
  (Fml.either (Fml.existsV fun D =>
     (Fml.existsV fun Z => (Fml.both (Fml.equal a (Term.pair D Z)) (Fml.compatible X o D Z))))
    (Fml.both (Fml.equal a X) (Fml.invariant X e m r o)))

def Here.optionHost  (_s : Scene M B) (X₀ e₀ m₀ r₀ o₀ a₀ : S.{u}) : Prop :=
  ((∃ D ∈ _s.V, (∃ Z ∈ _s.V, ((PSet.Equiv a₀ (pairSet D Z)) ∧ (Here.compatible _s X₀ o₀ D Z)))) ∨
    ((PSet.Equiv a₀ X₀) ∧ (Here.invariant _s X₀ e₀ m₀ r₀ o₀)))

theorem Runs.optionHost  {X e m r o a : Term B} {X₀ e₀ m₀ r₀ o₀ a₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (ho : Read s depth ρ o o₀)
    (ha : Read s depth ρ a a₀)
    : Runs s depth ρ (Fml.optionHost  X e m r o a) (Here.optionHost  s X₀ e₀ m₀ r₀ o₀ a₀) :=
  (Runs.either (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.both (Runs.equal ha.wk.wk (Read.pair Read.here.wk Read.here))
       (Runs.compatible hX.wk.wk ho.wk.wk Read.here.wk Read.here))))
    (Runs.both (Runs.equal ha hX) (Runs.invariant hX he hm hr ho)))

def Fml.row  (z X e m r o a : Term B) : Fml B :=
  (Fml.both (Fml.equal z (Term.pair (Term.pair X e) (Term.pair (Term.pair m r) (Term.pair o a))))
    (Fml.both (Fml.group X e m r o) (Fml.optionHost X e m r o a)))

def Here.row  (_s : Scene M B) (z₀ X₀ e₀ m₀ r₀ o₀ a₀ : S.{u}) : Prop :=
  ((PSet.Equiv z₀ (pairSet (pairSet X₀ e₀) (pairSet (pairSet m₀ r₀) (pairSet o₀ a₀)))) ∧
    ((Here.group _s X₀ e₀ m₀ r₀ o₀) ∧ (Here.optionHost _s X₀ e₀ m₀ r₀ o₀ a₀)))

theorem Runs.row  {z X e m r o a : Term B} {z₀ X₀ e₀ m₀ r₀ o₀ a₀ : S.{u}}
    (hz : Read s depth ρ z z₀)
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (ho : Read s depth ρ o o₀)
    (ha : Read s depth ρ a a₀)
    : Runs s depth ρ (Fml.row  z X e m r o a) (Here.row  s z₀ X₀ e₀ m₀ r₀ o₀ a₀) :=
  (Runs.both (Runs.equal hz (Read.pair (Read.pair hX he) (Read.pair (Read.pair hm hr) (Read.pair ho ha))))
    (Runs.both (Runs.group hX he hm hr ho) (Runs.optionHost hX he hm hr ho ha)))

def Fml.family  (T K : Term B) : Fml B :=
  (Fml.allIn T fun z =>
    (Fml.existsV fun X =>
     (Fml.existsV fun e =>
      (Fml.existsV fun m =>
       (Fml.existsV fun r =>
        (Fml.existsV fun o =>
         (Fml.existsV fun a => (Fml.both (Fml.row z X e m r o a) (Fml.weightLE o K)))))))))

def Here.family  (_s : Scene M B) (T₀ K₀ : S.{u}) : Prop :=
  (∀ z ∈ T₀, (∃ X ∈ _s.V, (∃ e ∈ _s.V, (∃ m ∈ _s.V, (∃ r ∈ _s.V, (∃ o ∈ _s.V, (∃ a ∈ _s.V, ((Here.row _s z X e m r o a) ∧ (Here.weightLE _s o K₀)))))))))

theorem Runs.family  {T K : Term B} {T₀ K₀ : S.{u}}
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.family  T K) (Here.family  s T₀ K₀) :=
  (Runs.allIn hT fun _ =>
    (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.existsV fun _ =>
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.existsV fun _ =>
          (Runs.both (Runs.row Read.here.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk
            Read.here.wk.wk.wk
            Read.here.wk.wk
            Read.here.wk
            Read.here)
           (Runs.weightLE Read.here.wk hK.wk.wk.wk.wk.wk.wk.wk)))))))))

end IU1795.Forcing
end
