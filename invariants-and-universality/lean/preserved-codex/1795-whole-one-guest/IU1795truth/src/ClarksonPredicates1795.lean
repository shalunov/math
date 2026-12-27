import VectorReading1795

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

def Fml.powerAt  (X p ν x t q : Term B) : Fml B :=
  (Fml.someIn X fun c => (Fml.both (Fml.has (Term.pair x c) ν) (Fml.op p c q t)))

def Here.powerAt (_s : Scene M B)  (X₀ p₀ ν₀ x₀ t₀ q₀ : S.{u}) : Prop :=
  (∃ c ∈ X₀, (((pairSet x₀ c) ∈ ν₀) ∧ (Here.op _s p₀ c q₀ t₀)))

theorem Runs.powerAt  {X p ν x t q : Term B} {X₀ p₀ ν₀ x₀ t₀ q₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hp : Read s depth ρ p p₀)
    (hν : Read s depth ρ ν ν₀)
    (hx : Read s depth ρ x x₀)
    (ht : Read s depth ρ t t₀)
    (hq : Read s depth ρ q q₀)
    : Runs s depth ρ (Fml.powerAt  X p ν x t q) (Here.powerAt s  X₀ p₀ ν₀ x₀ t₀ q₀) :=
  (Runs.someIn hX fun _ =>
    (Runs.both (Runs.has (Read.pair hx.wk Read.here) hν.wk) (Runs.op hp.wk Read.here hq.wk ht.wk)))

def Fml.comparison  (X p ν q a b l t x y i j : Term B) : Fml B :=
  (Fml.existsV fun x1 =>
    (Fml.existsV fun y1 =>
     (Fml.existsV fun i1 =>
      (Fml.existsV fun j1 =>
       (Fml.existsV fun z =>
        (Fml.existsV fun u =>
         (Fml.existsV fun v =>
          (Fml.both (Fml.powerAt X p ν x x1 q)
           (Fml.both (Fml.powerAt X p ν y y1 q)
            (Fml.both (Fml.powerAt X p ν i i1 q)
             (Fml.both (Fml.powerAt X p ν j j1 q)
              (Fml.both (Fml.op a x1 y1 z)
               (Fml.both (Fml.op a i1 j1 u) (Fml.both (Fml.op b z t v) (Fml.neg (Fml.has (Term.pair v u) l))))))))))))))))

def Here.comparison (_s : Scene M B)  (X₀ p₀ ν₀ q₀ a₀ b₀ l₀ t₀ x₀ y₀ i₀ j₀ : S.{u}) : Prop :=
  (∃ x1 ∈ _s.V, (∃ y1 ∈ _s.V, (∃ i1 ∈ _s.V, (∃ j1 ∈ _s.V, (∃ z ∈ _s.V, (∃ u ∈ _s.V, (∃ v ∈ _s.V, ((Here.powerAt _s X₀ p₀ ν₀ x₀ x1 q₀) ∧
           ((Here.powerAt _s X₀ p₀ ν₀ y₀ y1 q₀) ∧
            ((Here.powerAt _s X₀ p₀ ν₀ i₀ i1 q₀) ∧
             ((Here.powerAt _s X₀ p₀ ν₀ j₀ j1 q₀) ∧
              ((Here.op _s a₀ x1 y1 z) ∧
               ((Here.op _s a₀ i1 j1 u) ∧ ((Here.op _s b₀ z t₀ v) ∧ (¬ ((pairSet v u) ∈ l₀))))))))))))))))

theorem Runs.comparison  {X p ν q a b l t x y i j : Term B} {X₀ p₀ ν₀ q₀ a₀ b₀ l₀ t₀ x₀ y₀ i₀ j₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hp : Read s depth ρ p p₀)
    (hν : Read s depth ρ ν ν₀)
    (hq : Read s depth ρ q q₀)
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hl : Read s depth ρ l l₀)
    (ht : Read s depth ρ t t₀)
    (hx : Read s depth ρ x x₀)
    (hy : Read s depth ρ y y₀)
    (hi : Read s depth ρ i i₀)
    (hj : Read s depth ρ j j₀)
    : Runs s depth ρ (Fml.comparison  X p ν q a b l t x y i j) (Here.comparison s  X₀ p₀ ν₀ q₀ a₀ b₀ l₀ t₀ x₀ y₀ i₀ j₀) :=
  (Runs.existsV fun _ =>
    (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.existsV fun _ =>
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.existsV fun _ =>
          (Runs.both (Runs.powerAt hX.wk.wk.wk.wk.wk.wk.wk
            hp.wk.wk.wk.wk.wk.wk.wk
            hν.wk.wk.wk.wk.wk.wk.wk
            hx.wk.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk.wk
            hq.wk.wk.wk.wk.wk.wk.wk)
           (Runs.both (Runs.powerAt hX.wk.wk.wk.wk.wk.wk.wk
             hp.wk.wk.wk.wk.wk.wk.wk
             hν.wk.wk.wk.wk.wk.wk.wk
             hy.wk.wk.wk.wk.wk.wk.wk
             Read.here.wk.wk.wk.wk.wk
             hq.wk.wk.wk.wk.wk.wk.wk)
            (Runs.both (Runs.powerAt hX.wk.wk.wk.wk.wk.wk.wk
              hp.wk.wk.wk.wk.wk.wk.wk
              hν.wk.wk.wk.wk.wk.wk.wk
              hi.wk.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk
              hq.wk.wk.wk.wk.wk.wk.wk)
             (Runs.both (Runs.powerAt hX.wk.wk.wk.wk.wk.wk.wk
               hp.wk.wk.wk.wk.wk.wk.wk
               hν.wk.wk.wk.wk.wk.wk.wk
               hj.wk.wk.wk.wk.wk.wk.wk
               Read.here.wk.wk.wk
               hq.wk.wk.wk.wk.wk.wk.wk)
              (Runs.both (Runs.op ha.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk.wk)
               (Runs.both (Runs.op ha.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk Read.here.wk.wk.wk Read.here.wk)
                (Runs.both (Runs.op hb.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk ht.wk.wk.wk.wk.wk.wk.wk Read.here)
                 (Runs.neg (Runs.has (Read.pair Read.here Read.here.wk) hl.wk.wk.wk.wk.wk.wk.wk))))))))))))))))

def Fml.clarkson  (X l f a b p q U m r h ν : Term B) : Fml B :=
  (Fml.allIn U fun x =>
    (Fml.allIn U fun y =>
     (Fml.someIn X fun t =>
      (Fml.both (Fml.has (Term.pair (Term.tick (enumeration ((2:ℚ)⁻¹))) t) f)
       (Fml.existsV fun z =>
        (Fml.existsV fun d =>
         (Fml.existsV fun c =>
          (Fml.existsV fun i =>
           (Fml.existsV fun j =>
            (Fml.both (Fml.has (Term.pair y z) r)
             (Fml.both (Fml.op m x y d)
              (Fml.both (Fml.op m x z c)
               (Fml.both (Fml.op h t d i) (Fml.both (Fml.op h t c j) (Fml.comparison X p ν q a b l t x y i j)))))))))))))))

def Here.clarkson (_s : Scene M B)  (X₀ l₀ f₀ a₀ b₀ p₀ q₀ U₀ m₀ r₀ h₀ ν₀ : S.{u}) : Prop :=
  (∀ x ∈ U₀, (∀ y ∈ U₀, (∃ t ∈ X₀, (((pairSet (_s.N.tick (enumeration ((2:ℚ)⁻¹))) t) ∈ f₀) ∧
       (∃ z ∈ _s.V, (∃ d ∈ _s.V, (∃ c ∈ _s.V, (∃ i ∈ _s.V, (∃ j ∈ _s.V, (((pairSet y z) ∈ r₀) ∧
             ((Here.op _s m₀ x y d) ∧
              ((Here.op _s m₀ x z c) ∧
               ((Here.op _s h₀ t d i) ∧
                ((Here.op _s h₀ t c j) ∧ (Here.comparison _s X₀ p₀ ν₀ q₀ a₀ b₀ l₀ t x y i j)))))))))))))))

theorem Runs.clarkson  {X l f a b p q U m r h ν : Term B} {X₀ l₀ f₀ a₀ b₀ p₀ q₀ U₀ m₀ r₀ h₀ ν₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hl : Read s depth ρ l l₀)
    (hf : Read s depth ρ f f₀)
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hp : Read s depth ρ p p₀)
    (hq : Read s depth ρ q q₀)
    (hU : Read s depth ρ U U₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (hh : Read s depth ρ h h₀)
    (hν : Read s depth ρ ν ν₀)
    : Runs s depth ρ (Fml.clarkson  X l f a b p q U m r h ν) (Here.clarkson s  X₀ l₀ f₀ a₀ b₀ p₀ q₀ U₀ m₀ r₀ h₀ ν₀) :=
  (Runs.allIn hU fun _ =>
    (Runs.allIn hU.wk fun _ =>
     (Runs.someIn hX.wk.wk fun _ =>
      (Runs.both (Runs.has (Read.pair (Read.tick (enumeration ((2:ℚ)⁻¹))) Read.here) hf.wk.wk.wk)
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.existsV fun _ =>
          (Runs.existsV fun _ =>
           (Runs.existsV fun _ =>
            (Runs.both (Runs.has (Read.pair Read.here.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk) hr.wk.wk.wk.wk.wk.wk.wk.wk)
             (Runs.both (Runs.op hm.wk.wk.wk.wk.wk.wk.wk.wk
               Read.here.wk.wk.wk.wk.wk.wk.wk
               Read.here.wk.wk.wk.wk.wk.wk
               Read.here.wk.wk.wk)
              (Runs.both (Runs.op hm.wk.wk.wk.wk.wk.wk.wk.wk
                Read.here.wk.wk.wk.wk.wk.wk.wk
                Read.here.wk.wk.wk.wk
                Read.here.wk.wk)
               (Runs.both (Runs.op hh.wk.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk.wk.wk Read.here.wk)
                (Runs.both (Runs.op hh.wk.wk.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk.wk Read.here)
                 (Runs.comparison hX.wk.wk.wk.wk.wk.wk.wk.wk
                  hp.wk.wk.wk.wk.wk.wk.wk.wk
                  hν.wk.wk.wk.wk.wk.wk.wk.wk
                  hq.wk.wk.wk.wk.wk.wk.wk.wk
                  ha.wk.wk.wk.wk.wk.wk.wk.wk
                  hb.wk.wk.wk.wk.wk.wk.wk.wk
                  hl.wk.wk.wk.wk.wk.wk.wk.wk
                  Read.here.wk.wk.wk.wk.wk
                  Read.here.wk.wk.wk.wk.wk.wk.wk
                  Read.here.wk.wk.wk.wk.wk.wk
                  Read.here.wk
                  Read.here)))))))))))))))

def Fml.realGuest  (X l f a b p T K q : Term B) : Fml B :=
  (Fml.existsV fun U =>
    (Fml.existsV fun e =>
     (Fml.existsV fun m =>
      (Fml.existsV fun r =>
       (Fml.existsV fun o =>
        (Fml.existsV fun D =>
         (Fml.existsV fun Z =>
          (Fml.existsV fun h =>
           (Fml.existsV fun ν =>
            (Fml.both (Fml.guest T K U e m r o D Z)
             (Fml.both (Fml.moduleOver X U m f a b h)
              (Fml.both (Fml.metricNorm X U e D Z ν)
               (Fml.both (Fml.homogeneous X U f b p h ν) (Fml.clarkson X l f a b p q U m r h ν))))))))))))))

def Here.realGuest (_s : Scene M B)  (X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ q₀ : S.{u}) : Prop :=
  (∃ U ∈ _s.V, (∃ e ∈ _s.V, (∃ m ∈ _s.V, (∃ r ∈ _s.V, (∃ o ∈ _s.V, (∃ D ∈ _s.V, (∃ Z ∈ _s.V, (∃ h ∈ _s.V, (∃ ν ∈ _s.V, ((Here.guest _s T₀ K₀ U e m r o D Z) ∧
             ((Here.moduleOver _s X₀ U m f₀ a₀ b₀ h) ∧
              ((Here.metricNorm _s X₀ U e D Z ν) ∧
               ((Here.homogeneous _s X₀ U f₀ b₀ p₀ h ν) ∧ (Here.clarkson _s X₀ l₀ f₀ a₀ b₀ p₀ q₀ U m r h ν))))))))))))))

theorem Runs.realGuest  {X l f a b p T K q : Term B} {X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ q₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hl : Read s depth ρ l l₀)
    (hf : Read s depth ρ f f₀)
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hp : Read s depth ρ p p₀)
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    (hq : Read s depth ρ q q₀)
    : Runs s depth ρ (Fml.realGuest  X l f a b p T K q) (Here.realGuest s  X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ q₀) :=
  (Runs.existsV fun _ =>
    (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.existsV fun _ =>
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.existsV fun _ =>
          (Runs.existsV fun _ =>
           (Runs.existsV fun _ =>
            (Runs.both (Runs.guest hT.wk.wk.wk.wk.wk.wk.wk.wk.wk
              hK.wk.wk.wk.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk
              Read.here.wk.wk.wk
              Read.here.wk.wk)
             (Runs.both (Runs.moduleOver hX.wk.wk.wk.wk.wk.wk.wk.wk.wk
               Read.here.wk.wk.wk.wk.wk.wk.wk.wk
               Read.here.wk.wk.wk.wk.wk.wk
               hf.wk.wk.wk.wk.wk.wk.wk.wk.wk
               ha.wk.wk.wk.wk.wk.wk.wk.wk.wk
               hb.wk.wk.wk.wk.wk.wk.wk.wk.wk
               Read.here.wk)
              (Runs.both (Runs.metricNorm hX.wk.wk.wk.wk.wk.wk.wk.wk.wk
                Read.here.wk.wk.wk.wk.wk.wk.wk.wk
                Read.here.wk.wk.wk.wk.wk.wk.wk
                Read.here.wk.wk.wk
                Read.here.wk.wk
                Read.here)
               (Runs.both (Runs.homogeneous hX.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 Read.here.wk.wk.wk.wk.wk.wk.wk.wk
                 hf.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 hb.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 hp.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 Read.here.wk
                 Read.here)
                (Runs.clarkson hX.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 hl.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 hf.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 ha.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 hb.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 hp.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 hq.wk.wk.wk.wk.wk.wk.wk.wk.wk
                 Read.here.wk.wk.wk.wk.wk.wk.wk.wk
                 Read.here.wk.wk.wk.wk.wk.wk
                 Read.here.wk.wk.wk.wk.wk
                 Read.here.wk
                 Read.here))))))))))))))

def Fml.allGuests  (X l f a b p T K : Term B) : Fml B :=
  (Fml.both (Fml.torsion T K)
    (Fml.allIn X fun q =>
     (Fml.imp (Fml.has (Term.tick (enumeration 2)) q) (Fml.realGuest X l f a b p T K q))))

def Here.allGuests (_s : Scene M B)  (X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ : S.{u}) : Prop :=
  ((Here.torsion _s T₀ K₀) ∧
    (∀ q ∈ X₀, (((_s.N.tick (enumeration 2)) ∈ q) → (Here.realGuest _s X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ q))))

theorem Runs.allGuests  {X l f a b p T K : Term B} {X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hl : Read s depth ρ l l₀)
    (hf : Read s depth ρ f f₀)
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hp : Read s depth ρ p p₀)
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.allGuests  X l f a b p T K) (Here.allGuests s  X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀) :=
  (Runs.both (Runs.torsion hT hK)
    (Runs.allIn hX fun _ =>
     (Runs.imp (Runs.has (Read.tick (enumeration 2)) Read.here)
      (Runs.realGuest hX.wk hl.wk hf.wk ha.wk hb.wk hp.wk hT.wk hK.wk Read.here))))

def Fml.presented  (K H J : Term B) : Fml B :=
  (Fml.existsV fun X =>
    (Fml.existsV fun l =>
     (Fml.existsV fun f =>
      (Fml.existsV fun a =>
       (Fml.existsV fun b =>
        (Fml.existsV fun p =>
         (Fml.both (Fml.field X l f a b p)
          (Fml.forallV fun T =>
           (Fml.imp (Fml.family T K) (Fml.imp (Fml.short T J) (Fml.allGuests X l f a b p T H)))))))))))

def Here.presented (_s : Scene M B)  (K₀ H₀ J₀ : S.{u}) : Prop :=
  (∃ X ∈ _s.V, (∃ l ∈ _s.V, (∃ f ∈ _s.V, (∃ a ∈ _s.V, (∃ b ∈ _s.V, (∃ p ∈ _s.V, ((Here.field _s X l f a b p) ∧
          (∀ T ∈ _s.V, ((Here.family _s T K₀) → ((Here.short _s T J₀) → (Here.allGuests _s X l f a b p T H₀)))))))))))

theorem Runs.presented  {K H J : Term B} {K₀ H₀ J₀ : S.{u}}
    (hK : Read s depth ρ K K₀)
    (hH : Read s depth ρ H H₀)
    (hJ : Read s depth ρ J J₀)
    : Runs s depth ρ (Fml.presented  K H J) (Here.presented s  K₀ H₀ J₀) :=
  (Runs.existsV fun _ =>
    (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.existsV fun _ =>
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.both (Runs.field Read.here.wk.wk.wk.wk.wk
           Read.here.wk.wk.wk.wk
           Read.here.wk.wk.wk
           Read.here.wk.wk
           Read.here.wk
           Read.here)
          (Runs.forallV fun _ =>
           (Runs.imp (Runs.family Read.here hK.wk.wk.wk.wk.wk.wk.wk)
            (Runs.imp (Runs.short Read.here hJ.wk.wk.wk.wk.wk.wk.wk)
             (Runs.allGuests Read.here.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk
              Read.here.wk.wk.wk
              Read.here.wk.wk
              Read.here.wk
              Read.here
              hH.wk.wk.wk.wk.wk.wk.wk)))))))))))

end IU1795.Forcing
end
