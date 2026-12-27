import SetPredicates1795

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

def Fml.op  (m a b c : Term B) : Fml B :=
  (Fml.has (Term.pair (Term.pair a b) c) m)

def Here.op  (_s : Scene M B) (m₀ a₀ b₀ c₀ : S.{u}) : Prop :=
  ((pairSet (pairSet a₀ b₀) c₀) ∈ m₀)

theorem Runs.op  {m a b c : Term B} {m₀ a₀ b₀ c₀ : S.{u}}
    (hm : Read s depth ρ m m₀)
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hc : Read s depth ρ c c₀)
    : Runs s depth ρ (Fml.op  m a b c) (Here.op  s m₀ a₀ b₀ c₀) :=
  (Runs.has (Read.pair (Read.pair ha hb) hc) hm)

def Fml.squareFn  (a b m : Term B) : Fml B :=
  (Fml.existsV fun z => (Fml.both (Fml.square a z) (Fml.function z b m)))

def Here.squareFn  (_s : Scene M B) (a₀ b₀ m₀ : S.{u}) : Prop :=
  (∃ z ∈ _s.V, ((Here.square _s a₀ z) ∧ (Here.function _s z b₀ m₀)))

theorem Runs.squareFn  {a b m : Term B} {a₀ b₀ m₀ : S.{u}}
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hm : Read s depth ρ m m₀)
    : Runs s depth ρ (Fml.squareFn  a b m) (Here.squareFn  s a₀ b₀ m₀) :=
  (Runs.existsV fun _ =>
    (Runs.both (Runs.square ha.wk Read.here) (Runs.function Read.here hb.wk hm.wk)))

def Fml.algebra  (X e m r : Term B) : Fml B :=
  (Fml.both (Fml.has e X)
    (Fml.both (Fml.squareFn X X m)
     (Fml.both (Fml.function X X r)
      (Fml.both (Fml.allIn X fun i => (Fml.op m e i i))
       (Fml.both (Fml.allIn X fun i => (Fml.op m i e i))
        (Fml.both (Fml.forallV fun i =>
          (Fml.forallV fun j =>
           (Fml.imp (Fml.has (Term.pair i j) r) (Fml.both (Fml.op m i j e) (Fml.op m j i e)))))
         (Fml.forallV fun i =>
          (Fml.forallV fun j =>
           (Fml.forallV fun k =>
            (Fml.forallV fun a =>
             (Fml.forallV fun b =>
              (Fml.forallV fun d =>
               (Fml.imp (Fml.op m i j a) (Fml.imp (Fml.op m j k b) (Fml.iff (Fml.op m a k d) (Fml.op m i b d))))))))))))))))

def Here.algebra  (_s : Scene M B) (X₀ e₀ m₀ r₀ : S.{u}) : Prop :=
  ((e₀ ∈ X₀) ∧
    ((Here.squareFn _s X₀ X₀ m₀) ∧
     ((Here.function _s X₀ X₀ r₀) ∧
      ((∀ i ∈ X₀, (Here.op _s m₀ e₀ i i)) ∧
       ((∀ i ∈ X₀, (Here.op _s m₀ i e₀ i)) ∧
        ((∀ i ∈ _s.V, (∀ j ∈ _s.V, (((pairSet i j) ∈ r₀) → ((Here.op _s m₀ i j e₀) ∧ (Here.op _s m₀ j i e₀))))) ∧
         (∀ i ∈ _s.V, (∀ j ∈ _s.V, (∀ k ∈ _s.V, (∀ a ∈ _s.V, (∀ b ∈ _s.V, (∀ d ∈ _s.V, ((Here.op _s m₀ i j a) →
                ((Here.op _s m₀ j k b) → ((Here.op _s m₀ a k d) ↔ (Here.op _s m₀ i b d))))))))))))))))

theorem Runs.algebra  {X e m r : Term B} {X₀ e₀ m₀ r₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    : Runs s depth ρ (Fml.algebra  X e m r) (Here.algebra  s X₀ e₀ m₀ r₀) :=
  (Runs.both (Runs.has he hX)
    (Runs.both (Runs.squareFn hX hX hm)
     (Runs.both (Runs.function hX hX hr)
      (Runs.both (Runs.allIn hX fun _ => (Runs.op hm.wk he.wk Read.here Read.here))
       (Runs.both (Runs.allIn hX fun _ => (Runs.op hm.wk Read.here he.wk Read.here))
        (Runs.both (Runs.forallV fun _ =>
          (Runs.forallV fun _ =>
           (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here) hr.wk.wk)
            (Runs.both (Runs.op hm.wk.wk Read.here.wk Read.here he.wk.wk)
             (Runs.op hm.wk.wk Read.here Read.here.wk he.wk.wk)))))
         (Runs.forallV fun _ =>
          (Runs.forallV fun _ =>
           (Runs.forallV fun _ =>
            (Runs.forallV fun _ =>
             (Runs.forallV fun _ =>
              (Runs.forallV fun _ =>
               (Runs.imp (Runs.op hm.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk.wk)
                (Runs.imp (Runs.op hm.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk.wk.wk Read.here.wk)
                 (Runs.iff (Runs.op hm.wk.wk.wk.wk.wk.wk Read.here.wk.wk Read.here.wk.wk.wk Read.here)
                  (Runs.op hm.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk Read.here))))))))))))))))

def Fml.hausdorff  (X o : Term B) : Fml B :=
  (Fml.both (Fml.allIn o fun u => (Fml.included u X))
    (Fml.both (Fml.has X o)
     (Fml.both (Fml.someIn o fun u => (Fml.forallV fun i => (Fml.neg (Fml.has i u))))
      (Fml.both (Fml.allIn o fun u =>
        (Fml.allIn o fun v =>
         (Fml.someIn o fun w =>
          (Fml.forallV fun i => (Fml.iff (Fml.has i w) (Fml.both (Fml.has i u) (Fml.has i v)))))))
       (Fml.both (Fml.forallV fun f =>
         (Fml.imp (Fml.included f o)
          (Fml.someIn o fun w =>
           (Fml.forallV fun i => (Fml.iff (Fml.has i w) (Fml.someIn f fun u => (Fml.has i u)))))))
        (Fml.allIn X fun i =>
         (Fml.allIn X fun j =>
          (Fml.imp (Fml.neg (Fml.equal i j))
           (Fml.someIn o fun u =>
            (Fml.someIn o fun v =>
             (Fml.both (Fml.has i u) (Fml.both (Fml.has j v) (Fml.allIn u fun z => (Fml.neg (Fml.has z v)))))))))))))))

def Here.hausdorff  (_s : Scene M B) (X₀ o₀ : S.{u}) : Prop :=
  ((∀ u ∈ o₀, (Here.included _s u X₀)) ∧
    ((X₀ ∈ o₀) ∧
     ((∃ u ∈ o₀, (∀ i ∈ _s.V, (¬ (i ∈ u)))) ∧
      ((∀ u ∈ o₀, (∀ v ∈ o₀, (∃ w ∈ o₀, (∀ i ∈ _s.V, ((i ∈ w) ↔ ((i ∈ u) ∧ (i ∈ v))))))) ∧
       ((∀ f ∈ _s.V, ((Here.included _s f o₀) → (∃ w ∈ o₀, (∀ i ∈ _s.V, ((i ∈ w) ↔ (∃ u ∈ f, (i ∈ u))))))) ∧
        (∀ i ∈ X₀, (∀ j ∈ X₀, ((¬ (PSet.Equiv i j)) → (∃ u ∈ o₀, (∃ v ∈ o₀, ((i ∈ u) ∧ ((j ∈ v) ∧ (∀ z ∈ u, (¬ (z ∈ v)))))))))))))))

theorem Runs.hausdorff  {X o : Term B} {X₀ o₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (ho : Read s depth ρ o o₀)
    : Runs s depth ρ (Fml.hausdorff  X o) (Here.hausdorff  s X₀ o₀) :=
  (Runs.both (Runs.allIn ho fun _ => (Runs.included Read.here hX.wk))
    (Runs.both (Runs.has hX ho)
     (Runs.both (Runs.someIn ho fun _ => (Runs.forallV fun _ => (Runs.neg (Runs.has Read.here Read.here.wk))))
      (Runs.both (Runs.allIn ho fun _ =>
        (Runs.allIn ho.wk fun _ =>
         (Runs.someIn ho.wk.wk fun _ =>
          (Runs.forallV fun _ =>
           (Runs.iff (Runs.has Read.here Read.here.wk)
            (Runs.both (Runs.has Read.here Read.here.wk.wk.wk) (Runs.has Read.here Read.here.wk.wk)))))))
       (Runs.both (Runs.forallV fun _ =>
         (Runs.imp (Runs.included Read.here ho.wk)
          (Runs.someIn ho.wk fun _ =>
           (Runs.forallV fun _ =>
            (Runs.iff (Runs.has Read.here Read.here.wk)
             (Runs.someIn Read.here.wk.wk fun _ => (Runs.has Read.here.wk Read.here)))))))
        (Runs.allIn hX fun _ =>
         (Runs.allIn hX.wk fun _ =>
          (Runs.imp (Runs.neg (Runs.equal Read.here.wk Read.here))
           (Runs.someIn ho.wk.wk fun _ =>
            (Runs.someIn ho.wk.wk.wk fun _ =>
             (Runs.both (Runs.has Read.here.wk.wk.wk Read.here.wk)
              (Runs.both (Runs.has Read.here.wk.wk Read.here)
               (Runs.allIn Read.here.wk fun _ => (Runs.neg (Runs.has Read.here Read.here.wk)))))))))))))))

def Fml.continuous  (m r o : Term B) : Fml B :=
  (Fml.both (Fml.forallV fun i =>
     (Fml.forallV fun j =>
      (Fml.forallV fun k =>
       (Fml.imp (Fml.op m i j k)
        (Fml.allIn o fun u =>
         (Fml.imp (Fml.has k u)
          (Fml.someIn o fun v =>
           (Fml.someIn o fun w =>
            (Fml.both (Fml.has i v)
             (Fml.both (Fml.has j w)
              (Fml.allIn v fun a =>
               (Fml.allIn w fun b => (Fml.forallV fun z => (Fml.imp (Fml.op m a b z) (Fml.has z u)))))))))))))))
    (Fml.forallV fun i =>
     (Fml.forallV fun j =>
      (Fml.imp (Fml.has (Term.pair i j) r)
       (Fml.allIn o fun u =>
        (Fml.imp (Fml.has j u)
         (Fml.someIn o fun v =>
          (Fml.both (Fml.has i v)
           (Fml.allIn v fun a => (Fml.forallV fun b => (Fml.imp (Fml.has (Term.pair a b) r) (Fml.has b u))))))))))))

def Here.continuous  (_s : Scene M B) (m₀ r₀ o₀ : S.{u}) : Prop :=
  ((∀ i ∈ _s.V, (∀ j ∈ _s.V, (∀ k ∈ _s.V, ((Here.op _s m₀ i j k) →
        (∀ u ∈ o₀, ((k ∈ u) →
          (∃ v ∈ o₀, (∃ w ∈ o₀, ((i ∈ v) ∧ ((j ∈ w) ∧ (∀ a ∈ v, (∀ b ∈ w, (∀ z ∈ _s.V, ((Here.op _s m₀ a b z) → (z ∈ u))))))))))))))) ∧
    (∀ i ∈ _s.V, (∀ j ∈ _s.V, (((pairSet i j) ∈ r₀) →
       (∀ u ∈ o₀, ((j ∈ u) → (∃ v ∈ o₀, ((i ∈ v) ∧ (∀ a ∈ v, (∀ b ∈ _s.V, (((pairSet a b) ∈ r₀) → (b ∈ u))))))))))))

theorem Runs.continuous  {m r o : Term B} {m₀ r₀ o₀ : S.{u}}
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (ho : Read s depth ρ o o₀)
    : Runs s depth ρ (Fml.continuous  m r o) (Here.continuous  s m₀ r₀ o₀) :=
  (Runs.both (Runs.forallV fun _ =>
     (Runs.forallV fun _ =>
      (Runs.forallV fun _ =>
       (Runs.imp (Runs.op hm.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here)
        (Runs.allIn ho.wk.wk.wk fun _ =>
         (Runs.imp (Runs.has Read.here.wk Read.here)
          (Runs.someIn ho.wk.wk.wk.wk fun _ =>
           (Runs.someIn ho.wk.wk.wk.wk.wk fun _ =>
            (Runs.both (Runs.has Read.here.wk.wk.wk.wk.wk Read.here.wk)
             (Runs.both (Runs.has Read.here.wk.wk.wk.wk Read.here)
              (Runs.allIn Read.here.wk fun _ =>
               (Runs.allIn Read.here.wk fun _ =>
                (Runs.forallV fun _ =>
                 (Runs.imp (Runs.op hm.wk.wk.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here)
                  (Runs.has Read.here Read.here.wk.wk.wk.wk.wk)))))))))))))))
    (Runs.forallV fun _ =>
     (Runs.forallV fun _ =>
      (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here) hr.wk.wk)
       (Runs.allIn ho.wk.wk fun _ =>
        (Runs.imp (Runs.has Read.here.wk Read.here)
         (Runs.someIn ho.wk.wk.wk fun _ =>
          (Runs.both (Runs.has Read.here.wk.wk.wk Read.here)
           (Runs.allIn Read.here fun _ =>
            (Runs.forallV fun _ =>
             (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here) hr.wk.wk.wk.wk.wk.wk)
              (Runs.has Read.here Read.here.wk.wk.wk))))))))))))

def Fml.group  (X e m r o : Term B) : Fml B :=
  (Fml.both (Fml.algebra X e m r) (Fml.both (Fml.hausdorff X o) (Fml.continuous m r o)))

def Here.group  (_s : Scene M B) (X₀ e₀ m₀ r₀ o₀ : S.{u}) : Prop :=
  ((Here.algebra _s X₀ e₀ m₀ r₀) ∧ ((Here.hausdorff _s X₀ o₀) ∧ (Here.continuous _s m₀ r₀ o₀)))

theorem Runs.group  {X e m r o : Term B} {X₀ e₀ m₀ r₀ o₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (ho : Read s depth ρ o o₀)
    : Runs s depth ρ (Fml.group  X e m r o) (Here.group  s X₀ e₀ m₀ r₀ o₀) :=
  (Runs.both (Runs.algebra hX he hm hr) (Runs.both (Runs.hausdorff hX ho) (Runs.continuous hm hr ho)))

def Fml.weightLE  (o K : Term B) : Fml B :=
  (Fml.existsV fun u =>
    (Fml.existsV fun f =>
     (Fml.both (Fml.both (Fml.included u o)
       (Fml.allIn o fun w =>
        (Fml.allIn w fun i => (Fml.someIn u fun v => (Fml.both (Fml.has i v) (Fml.included v w))))))
      (Fml.inject u K f))))

def Here.weightLE  (_s : Scene M B) (o₀ K₀ : S.{u}) : Prop :=
  (∃ u ∈ _s.V, (∃ f ∈ _s.V, (((Here.included _s u o₀) ∧ (∀ w ∈ o₀, (∀ i ∈ w, (∃ v ∈ u, ((i ∈ v) ∧ (Here.included _s v w)))))) ∧
      (Here.inject _s u K₀ f))))

theorem Runs.weightLE  {o K : Term B} {o₀ K₀ : S.{u}}
    (ho : Read s depth ρ o o₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.weightLE  o K) (Here.weightLE  s o₀ K₀) :=
  (Runs.existsV fun _ =>
    (Runs.existsV fun _ =>
     (Runs.both (Runs.both (Runs.included Read.here.wk ho.wk.wk)
       (Runs.allIn ho.wk.wk fun _ =>
        (Runs.allIn Read.here fun _ =>
         (Runs.someIn Read.here.wk.wk.wk fun _ =>
          (Runs.both (Runs.has Read.here.wk Read.here) (Runs.included Read.here Read.here.wk.wk))))))
      (Runs.inject Read.here.wk hK.wk.wk Read.here))))

def Fml.densityLE  (X o K : Term B) : Fml B :=
  (Fml.existsV fun d =>
    (Fml.both (Fml.included d X)
     (Fml.both (Fml.atMost d K)
      (Fml.allIn o fun a => (Fml.allIn a fun _i => (Fml.someIn a fun j => (Fml.has j d)))))))

def Here.densityLE  (_s : Scene M B) (X₀ o₀ K₀ : S.{u}) : Prop :=
  (∃ d ∈ _s.V, ((Here.included _s d X₀) ∧ ((Here.atMost _s d K₀) ∧ (∀ a ∈ o₀, (∀ _i ∈ a, (∃ j ∈ a, (j ∈ d)))))))

theorem Runs.densityLE  {X o K : Term B} {X₀ o₀ K₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (ho : Read s depth ρ o o₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.densityLE  X o K) (Here.densityLE  s X₀ o₀ K₀) :=
  (Runs.existsV fun _ =>
    (Runs.both (Runs.included Read.here hX.wk)
     (Runs.both (Runs.atMost Read.here hK.wk)
      (Runs.allIn ho.wk fun _ =>
       (Runs.allIn Read.here fun _ => (Runs.someIn Read.here.wk fun _ => (Runs.has Read.here Read.here.wk.wk.wk)))))))

def Fml.invariant  (X e m r o : Term B) : Fml B :=
  (Fml.allIn o fun u =>
    (Fml.imp (Fml.has e u)
     (Fml.existsV fun a =>
      (Fml.both (Fml.someIn o fun v => (Fml.both (Fml.has e v) (Fml.included v a)))
       (Fml.both (Fml.included a u)
        (Fml.allIn a fun i =>
         (Fml.allIn X fun j =>
          (Fml.forallV fun b =>
           (Fml.imp (Fml.has (Term.pair j b) r)
            (Fml.forallV fun k =>
             (Fml.forallV fun y => (Fml.imp (Fml.op m i j k) (Fml.imp (Fml.op m b k y) (Fml.has y a))))))))))))))

def Here.invariant  (_s : Scene M B) (X₀ e₀ m₀ r₀ o₀ : S.{u}) : Prop :=
  (∀ u ∈ o₀, ((e₀ ∈ u) →
     (∃ a ∈ _s.V, ((∃ v ∈ o₀, ((e₀ ∈ v) ∧ (Here.included _s v a))) ∧
       ((Here.included _s a u) ∧
        (∀ i ∈ a, (∀ j ∈ X₀, (∀ b ∈ _s.V, (((pairSet j b) ∈ r₀) →
            (∀ k ∈ _s.V, (∀ y ∈ _s.V, ((Here.op _s m₀ i j k) → ((Here.op _s m₀ b k y) → (y ∈ a))))))))))))))

theorem Runs.invariant  {X e m r o : Term B} {X₀ e₀ m₀ r₀ o₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (ho : Read s depth ρ o o₀)
    : Runs s depth ρ (Fml.invariant  X e m r o) (Here.invariant  s X₀ e₀ m₀ r₀ o₀) :=
  (Runs.allIn ho fun _ =>
    (Runs.imp (Runs.has he.wk Read.here)
     (Runs.existsV fun _ =>
      (Runs.both (Runs.someIn ho.wk.wk fun _ =>
        (Runs.both (Runs.has he.wk.wk.wk Read.here) (Runs.included Read.here Read.here.wk)))
       (Runs.both (Runs.included Read.here Read.here.wk)
        (Runs.allIn Read.here fun _ =>
         (Runs.allIn hX.wk.wk.wk fun _ =>
          (Runs.forallV fun _ =>
           (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here) hr.wk.wk.wk.wk.wk)
            (Runs.forallV fun _ =>
             (Runs.forallV fun _ =>
              (Runs.imp (Runs.op hm.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk.wk.wk Read.here.wk)
               (Runs.imp (Runs.op hm.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here)
                (Runs.has Read.here Read.here.wk.wk.wk.wk.wk))))))))))))))

end IU1795.Forcing
end
