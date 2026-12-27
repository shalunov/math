import WholeList1795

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

def Fml.omittedGuest  (T K X e m r o D Z : Term B) : Fml B :=
  (Fml.both (Fml.group X e m r o)
    (Fml.both (Fml.compatible X o D Z)
     (Fml.both (Fml.translation e m D)
      (Fml.both (Fml.complete X D Z)
       (Fml.both (Fml.weightLE o K) (Fml.both (Fml.densityLE X o K) (Fml.excluded T X m o)))))))

def Here.omittedGuest (_s : Scene M B)  (T₀ K₀ X₀ e₀ m₀ r₀ o₀ D₀ Z₀ : S.{u}) : Prop :=
  ((Here.group _s X₀ e₀ m₀ r₀ o₀) ∧
    ((Here.compatible _s X₀ o₀ D₀ Z₀) ∧
     ((Here.translation _s e₀ m₀ D₀) ∧
      ((Here.complete _s X₀ D₀ Z₀) ∧
       ((Here.weightLE _s o₀ K₀) ∧ ((Here.densityLE _s X₀ o₀ K₀) ∧ (Here.excluded _s T₀ X₀ m₀ o₀)))))))

theorem Runs.omittedGuest  {T K X e m r o D Z : Term B} {T₀ K₀ X₀ e₀ m₀ r₀ o₀ D₀ Z₀ : S.{u}}
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    (hr : Read s depth ρ r r₀)
    (ho : Read s depth ρ o o₀)
    (hD : Read s depth ρ D D₀)
    (hZ : Read s depth ρ Z Z₀)
    : Runs s depth ρ (Fml.omittedGuest  T K X e m r o D Z) (Here.omittedGuest s  T₀ K₀ X₀ e₀ m₀ r₀ o₀ D₀ Z₀) :=
  (Runs.both (Runs.group hX he hm hr ho)
    (Runs.both (Runs.compatible hX ho hD hZ)
     (Runs.both (Runs.translation he hm hD)
      (Runs.both (Runs.complete hX hD hZ)
       (Runs.both (Runs.weightLE ho hK) (Runs.both (Runs.densityLE hX ho hK) (Runs.excluded hT hX hm ho)))))))

def Fml.elementary (q : ℕ) (T K : Term B) : Fml B :=
  (Fml.existsV fun X =>
    (Fml.existsV fun e =>
     (Fml.existsV fun m =>
      (Fml.existsV fun r =>
       (Fml.existsV fun o =>
        (Fml.existsV fun D =>
         (Fml.existsV fun Z => (Fml.both (Fml.omittedGuest T K X e m r o D Z) (Fml.period q X e m)))))))))

def Here.elementary (_s : Scene M B) (q : ℕ) (T₀ K₀ : S.{u}) : Prop :=
  (∃ X ∈ _s.V, (∃ e ∈ _s.V, (∃ m ∈ _s.V, (∃ r ∈ _s.V, (∃ o ∈ _s.V, (∃ D ∈ _s.V, (∃ Z ∈ _s.V, ((Here.omittedGuest _s T₀ K₀ X e m r o D Z) ∧ (Here.period _s q X e m)))))))))

theorem Runs.elementary (q : ℕ) {T K : Term B} {T₀ K₀ : S.{u}}
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.elementary q T K) (Here.elementary s q T₀ K₀) :=
  (Runs.existsV fun _ =>
    (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.existsV fun _ =>
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.existsV fun _ =>
          (Runs.both (Runs.omittedGuest hT.wk.wk.wk.wk.wk.wk.wk
            hK.wk.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk
            Read.here.wk.wk.wk
            Read.here.wk.wk
            Read.here.wk
            Read.here)
           (Runs.period q Read.here.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk)))))))))

def Fml.banach  (X l f a b p T K q : Term B) : Fml B :=
  (Fml.existsV fun U =>
    (Fml.existsV fun e =>
     (Fml.existsV fun m =>
      (Fml.existsV fun r =>
       (Fml.existsV fun o =>
        (Fml.existsV fun D =>
         (Fml.existsV fun Z =>
          (Fml.existsV fun h =>
           (Fml.existsV fun ν =>
            (Fml.both (Fml.omittedGuest T K U e m r o D Z)
             (Fml.both (Fml.moduleOver X U m f a b h)
              (Fml.both (Fml.metricNorm X U e D Z ν)
               (Fml.both (Fml.homogeneous X U f b p h ν) (Fml.clarkson X l f a b p q U m r h ν))))))))))))))

def Here.banach (_s : Scene M B)  (X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ q₀ : S.{u}) : Prop :=
  (∃ U ∈ _s.V, (∃ e ∈ _s.V, (∃ m ∈ _s.V, (∃ r ∈ _s.V, (∃ o ∈ _s.V, (∃ D ∈ _s.V, (∃ Z ∈ _s.V, (∃ h ∈ _s.V, (∃ ν ∈ _s.V, ((Here.omittedGuest _s T₀ K₀ U e m r o D Z) ∧
             ((Here.moduleOver _s X₀ U m f₀ a₀ b₀ h) ∧
              ((Here.metricNorm _s X₀ U e D Z ν) ∧
               ((Here.homogeneous _s X₀ U f₀ b₀ p₀ h ν) ∧ (Here.clarkson _s X₀ l₀ f₀ a₀ b₀ p₀ q₀ U m r h ν))))))))))))))

theorem Runs.banach  {X l f a b p T K q : Term B} {X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ q₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hl : Read s depth ρ l l₀)
    (hf : Read s depth ρ f f₀)
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hp : Read s depth ρ p p₀)
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    (hq : Read s depth ρ q q₀)
    : Runs s depth ρ (Fml.banach  X l f a b p T K q) (Here.banach s  X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ q₀) :=
  (Runs.existsV fun _ =>
    (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.existsV fun _ =>
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.existsV fun _ =>
          (Runs.existsV fun _ =>
           (Runs.existsV fun _ =>
            (Runs.both (Runs.omittedGuest hT.wk.wk.wk.wk.wk.wk.wk.wk.wk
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

def Fml.guests  (X l f a b p T K : Term B) : Fml B :=
  (Fml.both (Fml.elementary 2 T K)
    (Fml.both (Fml.allIndex fun (q : ℕ) => (Fml.imp (Fml.atom (q.Prime)) (Fml.elementary q T K)))
     (Fml.allIn X fun q =>
      (Fml.imp (Fml.has (Term.tick (enumeration 2)) q) (Fml.banach X l f a b p T K q)))))

def Here.guests (_s : Scene M B)  (X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ : S.{u}) : Prop :=
  ((Here.elementary _s 2 T₀ K₀) ∧
    ((∀ (q : ℕ), (( (q.Prime)) → (Here.elementary _s q T₀ K₀))) ∧
     (∀ q ∈ X₀, (((_s.N.tick (enumeration 2)) ∈ q) → (Here.banach _s X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ q)))))

theorem Runs.guests  {X l f a b p T K : Term B} {X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (hl : Read s depth ρ l l₀)
    (hf : Read s depth ρ f f₀)
    (ha : Read s depth ρ a a₀)
    (hb : Read s depth ρ b b₀)
    (hp : Read s depth ρ p p₀)
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.guests  X l f a b p T K) (Here.guests s  X₀ l₀ f₀ a₀ b₀ p₀ T₀ K₀) :=
  (Runs.both (Runs.elementary 2 hT hK)
    (Runs.both (Runs.allIndex fun (q : ℕ) => (Runs.imp (Runs.atom (q.Prime)) (Runs.elementary q hT hK)))
     (Runs.allIn hX fun _ =>
      (Runs.imp (Runs.has (Read.tick (enumeration 2)) Read.here)
       (Runs.banach hX.wk hl.wk hf.wk ha.wk hb.wk hp.wk hT.wk hK.wk Read.here)))))

def Fml.oneGuest  (K H J : Term B) : Fml B :=
  (Fml.existsV fun X =>
    (Fml.existsV fun l =>
     (Fml.existsV fun f =>
      (Fml.existsV fun a =>
       (Fml.existsV fun b =>
        (Fml.existsV fun p =>
         (Fml.both (Fml.field X l f a b p)
          (Fml.forallV fun T =>
           (Fml.imp (Fml.hosts T K) (Fml.imp (Fml.short T J) (Fml.guests X l f a b p T H)))))))))))

def Here.oneGuest (_s : Scene M B)  (K₀ H₀ J₀ : S.{u}) : Prop :=
  (∃ X ∈ _s.V, (∃ l ∈ _s.V, (∃ f ∈ _s.V, (∃ a ∈ _s.V, (∃ b ∈ _s.V, (∃ p ∈ _s.V, ((Here.field _s X l f a b p) ∧
          (∀ T ∈ _s.V, ((Here.hosts _s T K₀) → ((Here.short _s T J₀) → (Here.guests _s X l f a b p T H₀)))))))))))

theorem Runs.oneGuest  {K H J : Term B} {K₀ H₀ J₀ : S.{u}}
    (hK : Read s depth ρ K K₀)
    (hH : Read s depth ρ H H₀)
    (hJ : Read s depth ρ J J₀)
    : Runs s depth ρ (Fml.oneGuest  K H J) (Here.oneGuest s  K₀ H₀ J₀) :=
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
           (Runs.imp (Runs.hosts Read.here hK.wk.wk.wk.wk.wk.wk.wk)
            (Runs.imp (Runs.short Read.here hJ.wk.wk.wk.wk.wk.wk.wk)
             (Runs.guests Read.here.wk.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk.wk
              Read.here.wk.wk.wk.wk
              Read.here.wk.wk.wk
              Read.here.wk.wk
              Read.here.wk
              Read.here
              hH.wk.wk.wk.wk.wk.wk.wk)))))))))))

def Fml.cardinals (flag : Bool) (K H J : Term B) : Fml B :=
  (Fml.both (Fml.cardinal K)
    (Fml.both (Fml.cardinal J)
     (Fml.both (Fml.included H K)
      (Fml.both (Fml.neg (Fml.atMost K H))
       (Fml.both (Fml.powers (Term.initial ℵ₀) K)
        (Fml.both (Fml.powers K J) (Fml.imp (Fml.atom (flag = true)) (Fml.cardinal H))))))))

def Here.cardinals (_s : Scene M B) (flag : Bool) (K₀ H₀ J₀ : S.{u}) : Prop :=
  ((Here.cardinal _s K₀) ∧
    ((Here.cardinal _s J₀) ∧
     ((Here.included _s H₀ K₀) ∧
      ((¬ (Here.atMost _s K₀ H₀)) ∧
       ((Here.powers _s (segment M ℵ₀) K₀) ∧
        ((Here.powers _s K₀ J₀) ∧ (( (flag = true)) → (Here.cardinal _s H₀))))))))

theorem Runs.cardinals (flag : Bool) {K H J : Term B} {K₀ H₀ J₀ : S.{u}}
    (hK : Read s depth ρ K K₀)
    (hH : Read s depth ρ H H₀)
    (hJ : Read s depth ρ J J₀)
    : Runs s depth ρ (Fml.cardinals flag K H J) (Here.cardinals s flag K₀ H₀ J₀) :=
  (Runs.both (Runs.cardinal hK)
    (Runs.both (Runs.cardinal hJ)
     (Runs.both (Runs.included hH hK)
      (Runs.both (Runs.neg (Runs.atMost hK hH))
       (Runs.both (Runs.powers (Read.initial ℵ₀) hK)
        (Runs.both (Runs.powers hK hJ) (Runs.imp (Runs.atom (flag = true)) (Runs.cardinal hH))))))))

def Fml.printed (flag : Bool) (K H J : Term B) : Fml B :=
  (Fml.both (Fml.cardinals flag K H J) (Fml.oneGuest K H J))

def Here.printed (_s : Scene M B) (flag : Bool) (K₀ H₀ J₀ : S.{u}) : Prop :=
  ((Here.cardinals _s flag K₀ H₀ J₀) ∧ (Here.oneGuest _s K₀ H₀ J₀))

theorem Runs.printed (flag : Bool) {K H J : Term B} {K₀ H₀ J₀ : S.{u}}
    (hK : Read s depth ρ K K₀)
    (hH : Read s depth ρ H H₀)
    (hJ : Read s depth ρ J J₀)
    : Runs s depth ρ (Fml.printed flag K H J) (Here.printed s flag K₀ H₀ J₀) :=
  (Runs.both (Runs.cardinals flag hK hH hJ) (Runs.oneGuest hK hH hJ))

end IU1795.Forcing
end
