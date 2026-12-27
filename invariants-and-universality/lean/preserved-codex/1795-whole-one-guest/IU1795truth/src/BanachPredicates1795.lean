import FieldReading1795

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

def Fml.action  (X U h : Term B) : Fml B :=
  (Fml.existsV fun t =>
    (Fml.both (Fml.forallV fun z =>
      (Fml.iff (Fml.has z t) (Fml.someIn X fun a => (Fml.someIn U fun b => (Fml.equal z (Term.pair a b))))))
     (Fml.function t U h)))

def Here.action (_s : Scene M B)  (X₀ U₀ h₀ : S.{u}) : Prop :=
  (∃ t ∈ _s.V, ((∀ z ∈ _s.V, ((z ∈ t) ↔ (∃ a ∈ X₀, (∃ b ∈ U₀, (PSet.Equiv z (pairSet a b)))))) ∧
     (Here.function _s t U₀ h₀)))

theorem Runs.action  {X U h : Term B} {X₀ U₀ h₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hU : Read s depth ρ U U₀)
    (hh : Read s depth ρ h h₀)
    : Runs s depth ρ (Fml.action  X U h) (Here.action s  X₀ U₀ h₀) :=
  (Runs.existsV fun _ =>
    (Runs.both (Runs.forallV fun _ =>
      (Runs.iff (Runs.has Read.here Read.here.wk)
       (Runs.someIn hX.wk.wk fun _ =>
        (Runs.someIn hU.wk.wk.wk fun _ => (Runs.equal Read.here.wk.wk (Read.pair Read.here.wk Read.here))))))
     (Runs.function Read.here hU.wk hh.wk)))

def Fml.scalarOne  (X U f h : Term B) : Fml B :=
  (Fml.allIn X fun a =>
    (Fml.allIn U fun x =>
     (Fml.imp (Fml.has (Term.pair (Term.tick (enumeration 1)) a) f) (Fml.op h a x x))))

def Here.scalarOne (_s : Scene M B)  (X₀ U₀ f₀ h₀ : S.{u}) : Prop :=
  (∀ a ∈ X₀, (∀ x ∈ U₀, (((pairSet (_s.N.tick (enumeration 1)) a) ∈ f₀) → (Here.op _s h₀ a x x))))

theorem Runs.scalarOne  {X U f h : Term B} {X₀ U₀ f₀ h₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hU : Read s depth ρ U U₀)
    (hf : Read s depth ρ f f₀)
    (hh : Read s depth ρ h h₀)
    : Runs s depth ρ (Fml.scalarOne  X U f h) (Here.scalarOne s  X₀ U₀ f₀ h₀) :=
  (Runs.allIn hX fun _ =>
    (Runs.allIn hU.wk fun _ =>
     (Runs.imp (Runs.has (Read.pair (Read.tick (enumeration 1)) Read.here.wk) hf.wk.wk)
      (Runs.op hh.wk.wk Read.here.wk Read.here Read.here))))

def Fml.scalarMul  (X U b h : Term B) : Fml B :=
  (Fml.allIn X fun a =>
    (Fml.allIn X fun c =>
     (Fml.allIn X fun d =>
      (Fml.allIn U fun x =>
       (Fml.allIn U fun y =>
        (Fml.allIn U fun z =>
         (Fml.allIn U fun w =>
          (Fml.imp (Fml.op b a c d)
           (Fml.imp (Fml.op h c x y) (Fml.imp (Fml.op h a y z) (Fml.imp (Fml.op h d x w) (Fml.equal z w))))))))))))

def Here.scalarMul (_s : Scene M B)  (X₀ U₀ b₀ h₀ : S.{u}) : Prop :=
  (∀ a ∈ X₀, (∀ c ∈ X₀, (∀ d ∈ X₀, (∀ x ∈ U₀, (∀ y ∈ U₀, (∀ z ∈ U₀, (∀ w ∈ U₀, ((Here.op _s b₀ a c d) →
           ((Here.op _s h₀ c x y) → ((Here.op _s h₀ a y z) → ((Here.op _s h₀ d x w) → (PSet.Equiv z w))))))))))))

theorem Runs.scalarMul  {X U b h : Term B} {X₀ U₀ b₀ h₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hU : Read s depth ρ U U₀)
    (hb : Read s depth ρ b b₀)
    (hh : Read s depth ρ h h₀)
    : Runs s depth ρ (Fml.scalarMul  X U b h) (Here.scalarMul s  X₀ U₀ b₀ h₀) :=
  (Runs.allIn hX fun _ =>
    (Runs.allIn hX.wk fun _ =>
     (Runs.allIn hX.wk.wk fun _ =>
      (Runs.allIn hU.wk.wk.wk fun _ =>
       (Runs.allIn hU.wk.wk.wk.wk fun _ =>
        (Runs.allIn hU.wk.wk.wk.wk.wk fun _ =>
         (Runs.allIn hU.wk.wk.wk.wk.wk.wk fun _ =>
          (Runs.imp (Runs.op hb.wk.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk)
           (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk.wk.wk Read.here.wk.wk)
            (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk.wk Read.here.wk.wk Read.here.wk)
             (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk.wk.wk Read.here)
              (Runs.equal Read.here.wk Read.here))))))))))))

def Fml.linearV  (X U m h : Term B) : Fml B :=
  (Fml.allIn X fun a =>
    (Fml.allIn U fun x =>
     (Fml.allIn U fun y =>
      (Fml.allIn U fun z =>
       (Fml.allIn U fun i =>
        (Fml.allIn U fun j =>
         (Fml.allIn U fun k =>
          (Fml.allIn U fun w =>
           (Fml.imp (Fml.op m x y z)
            (Fml.imp (Fml.op h a x i)
             (Fml.imp (Fml.op h a y j) (Fml.imp (Fml.op h a z k) (Fml.imp (Fml.op m i j w) (Fml.equal k w))))))))))))))

def Here.linearV (_s : Scene M B)  (X₀ U₀ m₀ h₀ : S.{u}) : Prop :=
  (∀ a ∈ X₀, (∀ x ∈ U₀, (∀ y ∈ U₀, (∀ z ∈ U₀, (∀ i ∈ U₀, (∀ j ∈ U₀, (∀ k ∈ U₀, (∀ w ∈ U₀, ((Here.op _s m₀ x y z) →
            ((Here.op _s h₀ a x i) →
             ((Here.op _s h₀ a y j) → ((Here.op _s h₀ a z k) → ((Here.op _s m₀ i j w) → (PSet.Equiv k w))))))))))))))

theorem Runs.linearV  {X U m h : Term B} {X₀ U₀ m₀ h₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hU : Read s depth ρ U U₀)
    (hm : Read s depth ρ m m₀)
    (hh : Read s depth ρ h h₀)
    : Runs s depth ρ (Fml.linearV  X U m h) (Here.linearV s  X₀ U₀ m₀ h₀) :=
  (Runs.allIn hX fun _ =>
    (Runs.allIn hU.wk fun _ =>
     (Runs.allIn hU.wk.wk fun _ =>
      (Runs.allIn hU.wk.wk.wk fun _ =>
       (Runs.allIn hU.wk.wk.wk.wk fun _ =>
        (Runs.allIn hU.wk.wk.wk.wk.wk fun _ =>
         (Runs.allIn hU.wk.wk.wk.wk.wk.wk fun _ =>
          (Runs.allIn hU.wk.wk.wk.wk.wk.wk.wk fun _ =>
           (Runs.imp (Runs.op hm.wk.wk.wk.wk.wk.wk.wk.wk
             Read.here.wk.wk.wk.wk.wk.wk
             Read.here.wk.wk.wk.wk.wk
             Read.here.wk.wk.wk.wk)
            (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk)
             (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk.wk
               Read.here.wk.wk.wk.wk.wk.wk.wk
               Read.here.wk.wk.wk.wk.wk
               Read.here.wk.wk)
              (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk)
               (Runs.imp (Runs.op hm.wk.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk Read.here.wk.wk Read.here)
                (Runs.equal Read.here.wk Read.here))))))))))))))

def Fml.linearS  (X U m a h : Term B) : Fml B :=
  (Fml.allIn X fun r =>
    (Fml.allIn X fun t =>
     (Fml.allIn X fun d =>
      (Fml.allIn U fun x =>
       (Fml.allIn U fun i =>
        (Fml.allIn U fun j =>
         (Fml.allIn U fun k =>
          (Fml.allIn U fun w =>
           (Fml.imp (Fml.op a r t d)
            (Fml.imp (Fml.op h r x i)
             (Fml.imp (Fml.op h t x j) (Fml.imp (Fml.op h d x k) (Fml.imp (Fml.op m i j w) (Fml.equal k w))))))))))))))

def Here.linearS (_s : Scene M B)  (X₀ U₀ m₀ a₀ h₀ : S.{u}) : Prop :=
  (∀ r ∈ X₀, (∀ t ∈ X₀, (∀ d ∈ X₀, (∀ x ∈ U₀, (∀ i ∈ U₀, (∀ j ∈ U₀, (∀ k ∈ U₀, (∀ w ∈ U₀, ((Here.op _s a₀ r t d) →
            ((Here.op _s h₀ r x i) →
             ((Here.op _s h₀ t x j) → ((Here.op _s h₀ d x k) → ((Here.op _s m₀ i j w) → (PSet.Equiv k w))))))))))))))

theorem Runs.linearS  {X U m a h : Term B} {X₀ U₀ m₀ a₀ h₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hU : Read s depth ρ U U₀)
    (hm : Read s depth ρ m m₀)
    (ha : Read s depth ρ a a₀)
    (hh : Read s depth ρ h h₀)
    : Runs s depth ρ (Fml.linearS  X U m a h) (Here.linearS s  X₀ U₀ m₀ a₀ h₀) :=
  (Runs.allIn hX fun _ =>
    (Runs.allIn hX.wk fun _ =>
     (Runs.allIn hX.wk.wk fun _ =>
      (Runs.allIn hU.wk.wk.wk fun _ =>
       (Runs.allIn hU.wk.wk.wk.wk fun _ =>
        (Runs.allIn hU.wk.wk.wk.wk.wk fun _ =>
         (Runs.allIn hU.wk.wk.wk.wk.wk.wk fun _ =>
          (Runs.allIn hU.wk.wk.wk.wk.wk.wk.wk fun _ =>
           (Runs.imp (Runs.op ha.wk.wk.wk.wk.wk.wk.wk.wk
             Read.here.wk.wk.wk.wk.wk.wk.wk
             Read.here.wk.wk.wk.wk.wk.wk
             Read.here.wk.wk.wk.wk.wk)
            (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk
              Read.here.wk.wk.wk)
             (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk.wk)
              (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk)
               (Runs.imp (Runs.op hm.wk.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk Read.here.wk.wk Read.here)
                (Runs.equal Read.here.wk Read.here))))))))))))))

def Fml.moduleOver  (X U m f a b h : Term B) : Fml B :=
  (Fml.both (Fml.action X U h)
    (Fml.both (Fml.scalarOne X U f h)
     (Fml.both (Fml.scalarMul X U b h) (Fml.both (Fml.linearV X U m h) (Fml.linearS X U m a h)))))

def Here.moduleOver (_s : Scene M B)  (X₀ U₀ m₀ f₀ a₀ b₀ h₀ : S.{u}) : Prop :=
  ((Here.action _s X₀ U₀ h₀) ∧
    ((Here.scalarOne _s X₀ U₀ f₀ h₀) ∧
     ((Here.scalarMul _s X₀ U₀ b₀ h₀) ∧
      ((Here.linearV _s X₀ U₀ m₀ h₀) ∧ (Here.linearS _s X₀ U₀ m₀ a₀ h₀)))))

theorem Runs.moduleOver  {X U m f a b h : Term B} {X₀ U₀ m₀ f₀ a₀ b₀ h₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hU : Read s depth ρ U U₀)
    (hm : Read s depth ρ m m₀)
    (hf : Read s depth ρ f f₀)
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hh : Read s depth ρ h h₀)
    : Runs s depth ρ (Fml.moduleOver  X U m f a b h) (Here.moduleOver s  X₀ U₀ m₀ f₀ a₀ b₀ h₀) :=
  (Runs.both (Runs.action hX hU hh)
    (Runs.both (Runs.scalarOne hX hU hf hh)
     (Runs.both (Runs.scalarMul hX hU hb hh)
      (Runs.both (Runs.linearV hX hU hm hh) (Runs.linearS hX hU hm ha hh)))))

def Fml.metricNorm  (X U e D Z g : Term B) : Fml B :=
  (Fml.both (Fml.function U X g)
    (Fml.allIn X fun t =>
     (Fml.allIn U fun x =>
      (Fml.imp (Fml.has (Term.pair x t) g)
       (Fml.allIndex fun (n : ℕ) =>
        (Fml.allIndex fun (k : ℕ) =>
         (Fml.iff (Fml.less D Z e x (Term.pair (Term.tick n) (Term.tick k)))
          (Fml.someIndex fun (r : ℚ) =>
           (Fml.both (Fml.atom ((r:ℝ) < dyad n k)) (Fml.neg (Fml.has (Term.tick (enumeration r)) t)))))))))))

def Here.metricNorm (_s : Scene M B)  (X₀ U₀ e₀ D₀ Z₀ g₀ : S.{u}) : Prop :=
  ((Here.function _s U₀ X₀ g₀) ∧
    (∀ t ∈ X₀, (∀ x ∈ U₀, (((pairSet x t) ∈ g₀) →
       (∀ (n : ℕ), (∀ (k : ℕ), ((Here.less _s D₀ Z₀ e₀ x (pairSet (_s.N.tick n) (_s.N.tick k))) ↔
          (∃ (r : ℚ), (( ((r:ℝ) < dyad n k)) ∧ (¬ ((_s.N.tick (enumeration r)) ∈ t)))))))))))

theorem Runs.metricNorm  {X U e D Z g : Term B} {X₀ U₀ e₀ D₀ Z₀ g₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hU : Read s depth ρ U U₀)
    (he : Read s depth ρ e e₀)
    (hD : Read s depth ρ D D₀)
    (hZ : Read s depth ρ Z Z₀)
    (hg : Read s depth ρ g g₀)
    : Runs s depth ρ (Fml.metricNorm  X U e D Z g) (Here.metricNorm s  X₀ U₀ e₀ D₀ Z₀ g₀) :=
  (Runs.both (Runs.function hU hX hg)
    (Runs.allIn hX fun _ =>
     (Runs.allIn hU.wk fun _ =>
      (Runs.imp (Runs.has (Read.pair Read.here Read.here.wk) hg.wk.wk)
       (Runs.allIndex fun (n : ℕ) =>
        (Runs.allIndex fun (k : ℕ) =>
         (Runs.iff (Runs.less hD.wk.wk hZ.wk.wk he.wk.wk Read.here (Read.pair (Read.tick n) (Read.tick k)))
          (Runs.someIndex fun (r : ℚ) =>
           (Runs.both (Runs.atom ((r:ℝ) < dyad n k)) (Runs.neg (Runs.has (Read.tick (enumeration r)) Read.here.wk)))))))))))

def Fml.homogeneous  (X U f b p h g : Term B) : Fml B :=
  (Fml.allIn X fun a =>
    (Fml.allIn X fun l =>
     (Fml.allIn X fun j =>
      (Fml.allIn X fun t =>
       (Fml.allIn X fun z =>
        (Fml.allIn U fun x =>
         (Fml.allIn U fun y =>
          (Fml.imp (Fml.has (Term.pair (Term.tick (enumeration 1)) l) f)
           (Fml.imp (Fml.op h a x y)
            (Fml.imp (Fml.has (Term.pair x t) g)
             (Fml.imp (Fml.has (Term.pair y z) g) (Fml.imp (Fml.op p a l j) (Fml.op b j t z)))))))))))))

def Here.homogeneous (_s : Scene M B)  (X₀ U₀ f₀ b₀ p₀ h₀ g₀ : S.{u}) : Prop :=
  (∀ a ∈ X₀, (∀ l ∈ X₀, (∀ j ∈ X₀, (∀ t ∈ X₀, (∀ z ∈ X₀, (∀ x ∈ U₀, (∀ y ∈ U₀, (((pairSet (_s.N.tick (enumeration 1)) l) ∈ f₀) →
           ((Here.op _s h₀ a x y) →
            (((pairSet x t) ∈ g₀) → (((pairSet y z) ∈ g₀) → ((Here.op _s p₀ a l j) → (Here.op _s b₀ j t z)))))))))))))

theorem Runs.homogeneous  {X U f b p h g : Term B} {X₀ U₀ f₀ b₀ p₀ h₀ g₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hU : Read s depth ρ U U₀)
    (hf : Read s depth ρ f f₀)
    (hb : Read s depth ρ b b₀)
    (hp : Read s depth ρ p p₀)
    (hh : Read s depth ρ h h₀)
    (hg : Read s depth ρ g g₀)
    : Runs s depth ρ (Fml.homogeneous  X U f b p h g) (Here.homogeneous s  X₀ U₀ f₀ b₀ p₀ h₀ g₀) :=
  (Runs.allIn hX fun _ =>
    (Runs.allIn hX.wk fun _ =>
     (Runs.allIn hX.wk.wk fun _ =>
      (Runs.allIn hX.wk.wk.wk fun _ =>
       (Runs.allIn hX.wk.wk.wk.wk fun _ =>
        (Runs.allIn hU.wk.wk.wk.wk.wk fun _ =>
         (Runs.allIn hU.wk.wk.wk.wk.wk.wk fun _ =>
          (Runs.imp (Runs.has (Read.pair (Read.tick (enumeration 1)) Read.here.wk.wk.wk.wk.wk) hf.wk.wk.wk.wk.wk.wk.wk)
           (Runs.imp (Runs.op hh.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk.wk Read.here.wk Read.here)
            (Runs.imp (Runs.has (Read.pair Read.here.wk Read.here.wk.wk.wk) hg.wk.wk.wk.wk.wk.wk.wk)
             (Runs.imp (Runs.has (Read.pair Read.here Read.here.wk.wk) hg.wk.wk.wk.wk.wk.wk.wk)
              (Runs.imp (Runs.op hp.wk.wk.wk.wk.wk.wk.wk
                Read.here.wk.wk.wk.wk.wk.wk
                Read.here.wk.wk.wk.wk.wk
                Read.here.wk.wk.wk.wk)
               (Runs.op hb.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk.wk.wk Read.here.wk.wk)))))))))))))

end IU1795.Forcing
end
