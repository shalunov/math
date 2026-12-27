import OmissionReading1795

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

def Fml.multiple (q : ℕ) (X e m a y : Term B) : Fml B :=
  match q with
  | 0 => .equal y e
  | k+1 => .someIn X fun z => .both (multiple k X e m a z) (.op m z a y)

def Here.multiple (s : Scene M B) (q : ℕ) (X e m a y : S.{u}) : Prop :=
  match q with
  | 0 => y.Equiv e
  | k+1 => ∃ z ∈ X, multiple s k X e m a z ∧ Here.op s m z a y

theorem Runs.multiple (q : ℕ) {s : Scene M B} {n : ℕ} {x : Assign S.{u}}
    {X e m a y : Term B} {U b f i j : S.{u}}
    (hX : Read s n x X U) (he : Read s n x e b) (hm : Read s n x m f)
    (ha : Read s n x a i) (hy : Read s n x y j) :
    Runs s n x (.multiple q X e m a y) (Here.multiple s q U b f i j) := by
  induction q generalizing n x y j with
  | zero =>
    rw [Fml.multiple, Here.multiple]
    exact Runs.equal hy he
  | succ k ih =>
    rw [Fml.multiple, Here.multiple]
    exact Runs.someIn hX fun _ => Runs.both (ih hX.wk he.wk hm.wk ha.wk Read.here)
      (Runs.op hm.wk Read.here ha.wk hy.wk)

theorem readMultiple {s : Scene M B} {d : Weight.Raw.{u}} {a y : S.{u}} (q : ℕ) :
    Here.multiple s q d.X d.e d.mul a y ↔ Multiple d a q y := by
  induction q generalizing y with
  | zero => rw [Here.multiple,Multiple]
  | succ k ih =>
    rw [Here.multiple,Multiple]
    exact exists_congr fun _ => and_congr_right fun _ => and_congr ih Iff.rfl


variable {s : Scene M B} {depth : ℕ} {ρ : Assign S.{u}}
  {t w : Term B} {a b : S.{u}} {f g : Fml B} {p q : Prop}

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def Fml.period (q : ℕ) (X e m : Term B) : Fml B :=
  (Fml.both (Fml.allIn X fun a =>
     (Fml.both (Fml.multiple q X e m a e)
      (Fml.forallV fun y => (Fml.imp (Fml.multiple q X e m a y) (Fml.equal y e)))))
    (Fml.someIn X fun a =>
     (Fml.both (Fml.multiple q X e m a e)
      (Fml.allIndex fun (k : ℕ) => (Fml.imp (Fml.multiple k X e m a e) (Fml.atom (q ∣ k)))))))

def Here.period (_s : Scene M B) (q : ℕ) (X₀ e₀ m₀ : S.{u}) : Prop :=
  ((∀ a ∈ X₀, ((Here.multiple _s q X₀ e₀ m₀ a e₀) ∧
      (∀ y ∈ _s.V, ((Here.multiple _s q X₀ e₀ m₀ a y) → (PSet.Equiv y e₀))))) ∧
    (∃ a ∈ X₀, ((Here.multiple _s q X₀ e₀ m₀ a e₀) ∧
      (∀ (k : ℕ), ((Here.multiple _s k X₀ e₀ m₀ a e₀) → ( (q ∣ k)))))))

theorem Runs.period (q : ℕ) {X e m : Term B} {X₀ e₀ m₀ : S.{u}}
    (hX : Read s depth ρ X X₀)
    (he : Read s depth ρ e e₀)
    (hm : Read s depth ρ m m₀)
    : Runs s depth ρ (Fml.period q X e m) (Here.period s q X₀ e₀ m₀) :=
  (Runs.both (Runs.allIn hX fun _ =>
     (Runs.both (Runs.multiple q hX.wk he.wk hm.wk Read.here he.wk)
      (Runs.forallV fun _ =>
       (Runs.imp (Runs.multiple q hX.wk.wk he.wk.wk hm.wk.wk Read.here.wk Read.here)
        (Runs.equal Read.here he.wk.wk)))))
    (Runs.someIn hX fun _ =>
     (Runs.both (Runs.multiple q hX.wk he.wk hm.wk Read.here he.wk)
      (Runs.allIndex fun (k : ℕ) =>
       (Runs.imp (Runs.multiple k hX.wk he.wk hm.wk Read.here he.wk) (Runs.atom (q ∣ k)))))))

def Fml.primeGuest (q : ℕ) (T K : Term B) : Fml B :=
  (Fml.existsV fun X =>
    (Fml.existsV fun e =>
     (Fml.existsV fun m =>
      (Fml.existsV fun r =>
       (Fml.existsV fun o =>
        (Fml.existsV fun D =>
         (Fml.existsV fun Z => (Fml.both (Fml.guest T K X e m r o D Z) (Fml.period q X e m)))))))))

def Here.primeGuest (_s : Scene M B) (q : ℕ) (T₀ K₀ : S.{u}) : Prop :=
  (∃ X ∈ _s.V, (∃ e ∈ _s.V, (∃ m ∈ _s.V, (∃ r ∈ _s.V, (∃ o ∈ _s.V, (∃ D ∈ _s.V, (∃ Z ∈ _s.V, ((Here.guest _s T₀ K₀ X e m r o D Z) ∧ (Here.period _s q X e m)))))))))

theorem Runs.primeGuest (q : ℕ) {T K : Term B} {T₀ K₀ : S.{u}}
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.primeGuest q T K) (Here.primeGuest s q T₀ K₀) :=
  (Runs.existsV fun _ =>
    (Runs.existsV fun _ =>
     (Runs.existsV fun _ =>
      (Runs.existsV fun _ =>
       (Runs.existsV fun _ =>
        (Runs.existsV fun _ =>
         (Runs.existsV fun _ =>
          (Runs.both (Runs.guest hT.wk.wk.wk.wk.wk.wk.wk
            hK.wk.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk.wk
            Read.here.wk.wk.wk.wk
            Read.here.wk.wk.wk
            Read.here.wk.wk
            Read.here.wk
            Read.here)
           (Runs.period q Read.here.wk.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk.wk Read.here.wk.wk.wk.wk)))))))))

def Fml.torsion  (T K : Term B) : Fml B :=
  (Fml.both (Fml.primeGuest 2 T K)
    (Fml.allIndex fun (q : ℕ) => (Fml.imp (Fml.atom (q.Prime)) (Fml.primeGuest q T K))))

def Here.torsion (_s : Scene M B)  (T₀ K₀ : S.{u}) : Prop :=
  ((Here.primeGuest _s 2 T₀ K₀) ∧ (∀ (q : ℕ), (( (q.Prime)) → (Here.primeGuest _s q T₀ K₀))))

theorem Runs.torsion  {T K : Term B} {T₀ K₀ : S.{u}}
    (hT : Read s depth ρ T T₀)
    (hK : Read s depth ρ K K₀)
    : Runs s depth ρ (Fml.torsion  T K) (Here.torsion s  T₀ K₀) :=
  (Runs.both (Runs.primeGuest 2 hT hK)
    (Runs.allIndex fun (q : ℕ) => (Runs.imp (Runs.atom (q.Prime)) (Runs.primeGuest q hT hK))))

theorem readsPeriod {q : ℕ} {g : Weight.Raw.{u}} (v : Killed g q) (i : ExactOrder g q) :
    Here.period s q g.X g.e g.mul := by
  obtain ⟨x,hx,p,u⟩ := i
  refine ⟨fun a ha => ⟨?_,fun y _ l => (v a ha).2 y ?_⟩,x,hx,?_,fun k l => u k ?_⟩
  · exact (readMultiple (s := s) (d := g) q).mpr (v _ ha).1
  · exact (readMultiple (s := s) (d := g) q).mp l
  · exact (readMultiple (s := s) (d := g) q).mpr p
  exact (readMultiple (s := s) (d := g) k).mp l

theorem readsPrime {q : ℕ} {K T : S.{u}} (h : PrimeWithOrder s.V s.N K T q) :
    Here.primeGuest s q T K := by
  obtain ⟨_,_,_,_,_,_,_,w,u,v,i,l,p,o⟩ := h
  have c := w.sound
  exact ⟨_,c.carrier,_,s.down c.carrier c.unit,_,c.product,_,c.inverse,_,c.topology,
    _,w.metric.distance,_,w.metric.values,guestReading w u l p o,readsPeriod v i⟩

end IU1795.Forcing
end
