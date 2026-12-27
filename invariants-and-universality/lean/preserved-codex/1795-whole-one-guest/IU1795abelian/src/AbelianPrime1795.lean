import ExplicitCommutation1795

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
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {κ θ : Cardinal.{u}}
  {s : Scene M B} {n : ℕ} {ρ : Assign S.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

/-- Preserve the same carrier, operation, metric and topology throughout. -/
def Here.taggedAbelian (s : Scene M B) (q : ℕ) (Y K : S.{u}) :=
  ∃ X ∈ s.V, ∃ e ∈ s.V, ∃ m ∈ s.V, ∃ r ∈ s.V, ∃ o ∈ s.V, ∃ D ∈ s.V, ∃ Z ∈ s.V,
    Here.guest s Y K X e m r o D Z ∧ Here.commutes s m ∧ Here.period s q X e m

theorem readsAbelianPrime {q : ℕ} {Y K : S.{u}} (h : PrimeWithOrder s.V s.N K Y q) :
    Here.taggedAbelian s q Y K := by
  obtain ⟨_,_,_,_,_,_,_,w,u,v,i,l,p,o⟩ := h
  have c := w.sound
  exact ⟨_,c.carrier,_,s.down c.carrier c.unit,_,c.product,_,c.inverse,_,c.topology,
    _,w.metric.distance,_,w.metric.values,guestReading w u l p o,
    commutesOfMetricGuest w,readsPeriod v i⟩

/-- In particular the old tagged reader retains this fact in its guest. -/
theorem taggedExplicit {q : ℕ} {Y K : S.{u}} (h : Here.primeGuest s q Y K) :
    Here.taggedAbelian s q Y K := by
  obtain ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,g,z⟩ := h
  exact ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,g,Here.guestCommutes g,z⟩

def Fml.elementaryAbelian (q : ℕ) (T K : Term B) : Fml B :=
  .existsV fun X => .existsV fun e => .existsV fun m => .existsV fun r =>
  .existsV fun o => .existsV fun D => .existsV fun Z =>
    .both (.omittedGuest T K X e m r o D Z) (.both (.commutes m) (.period q X e m))

def Here.elementaryAbelian (s : Scene M B) (q : ℕ) (T K : S.{u}) :=
  ∃ X ∈ s.V, ∃ e ∈ s.V, ∃ m ∈ s.V, ∃ r ∈ s.V, ∃ o ∈ s.V, ∃ D ∈ s.V, ∃ Z ∈ s.V,
    Here.omittedGuest s T K X e m r o D Z ∧ Here.commutes s m ∧ Here.period s q X e m

theorem Fml.abelian_eq (q : ℕ) (T K : Term B) :
    elementaryAbelian q T K = elementary q T K := by
  simp only [elementaryAbelian,omittedLaw,elementary]

theorem Here.abelian_iff (q : ℕ) (T K : S.{u}) :
    Here.elementaryAbelian s q T K ↔ Here.elementary s q T K := by
  constructor
  · rintro ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,g,_,z⟩
    exact ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,g,z⟩
  rintro ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,g,z⟩
  exact ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,g,Here.omittedCommutes g,z⟩

theorem Runs.elementaryAbelian (q : ℕ) {T K : Term B} {t k : S.{u}}
    (hT : Read s n ρ T t) (hK : Read s n ρ K k) :
    Runs s n ρ (.elementaryAbelian q T K) (Here.elementaryAbelian s q t k) := by
  rw [Fml.abelian_eq,Here.abelian_iff]
  exact Runs.elementary q hT hK

theorem Transfers.abelian {T Y K : S.{u}} {q : ℕ} (t : Transfers s T Y)
    (h : Here.taggedAbelian s q Y K) : Here.elementaryAbelian s q T K := by
  obtain ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,g,comm,z⟩ := h
  exact ⟨_,a,_,b,_,c,_,d,_,u,_,v,_,w,t.guest g,comm,z⟩

end IU1795.Forcing
end
