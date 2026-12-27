import BankReadback1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {I : Type u} [Nontrivial I] [Fintype I] {X : I → Type u} {v : View M X κ}
  {clock : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {k : ℕ} {p : Fin k ≃ I} {n ord W r table : S.{u}}
  {D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}

structure Match (D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ))
    (H : Hosts V) (code : ResultCode M V κ Rl) (clock : Clock (segment M ℵ₀))
    (v : View M X κ) (p : Fin k ≃ I) (n ord J W r : S.{u}) : Prop where
  trace : ∀ h j s a t b u, RawWordTrace H code clock n (axisSet M I) ord h j s a t b u ↔
    u ∈ H.pool ∧ H.word code h j s a t b (orderKeys M p) u
  transport : ∃ Z f, BankAgreement H code clock (orderKeys M p) n (axisSet M I) ord
    J v.args v.rules W r Z f ∧ (∀ arg, arg ∈ Z ↔ pairSet n arg ∈ D₀.args) ∧
    ∀ F ∈ V, SetFunction (axisSet M (TaggedFace X)) (segment M κ) F →
      ∀ x : Tuple (Axes X M), ∃ t ∈ v.args, ∃ arg ∈ Z, pairSet t arg ∈ f ∧
        Hosts.linked X M κ F t (forget X x) ∧ ∀ i : Fin k, ∀ b,
          pairSet (slot X M x (p i)) b ∈ F ↔ pairSet (clock.tick i.val) b ∈ arg

theorem matchChart (c : Frame V m)
    (down : ∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀))
    (hj : J ∈ V) (d : DomainsIn V θ v)
    (q : Positions V clock n (axisSet M I) ord (orderKeys M p))
    (miss : H.Miss code (orderKeys M p) v J W table)
    (ans : Answers H code clock (axisSet M I) J r) :
    Match D₀ H code clock v p n ord J W r := by
  obtain ⟨Z,f,a,read⟩ := arguments c D₀ q code.omega d.positions code.kappa d.args d.exact.arguments
  exact ⟨fun _ _ _ _ _ _ _ => traceIff c down q,
    Z,f,bankAgreement c down hj d.positions q a miss.bank ans,read,
    fun _ hf fn => slotLabels c code.kappa d q a hf fn⟩

/-- The same bounded relation r works before the finite order, test
values and arguments are chosen. The old bank and table stay per order. -/
def AtAxes (D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ))
    (H : Hosts V) (code : ResultCode M V κ Rl) (clock : Clock (segment M ℵ₀))
    (v : View M X κ) (k : ℕ) (T J mapping L Y f : S.{u}) :=
  ∃ r, Answers H code clock (axisSet M I) J r ∧
    (∀ n : S.{u}, n.Equiv (clock.tick k) → ∀ ord ∈ V, OrderGraph n (axisSet M I) ord →
      ∃ p : Fin k ≃ I, Positions V clock n (axisSet M I) ord (orderKeys M p)) ∧
    ∀ p : Fin k ≃ I, ∃ W table, H.Miss code (orderKeys M p) v J W table ∧
      excludes code H J L Y f table X p ∧
      Images.Comparison code H clock T J mapping L Y f table X p ∧
      ∀ n : S.{u}, n.Equiv (clock.tick k) →
        (∃ ord, Positions V clock n (axisSet M I) ord (orderKeys M p)) ∧
        ∀ ord, Positions V clock n (axisSet M I) ord (orderKeys M p) →
          Match D₀ H code clock v p n ord J W r

end IU1795.Ordinary.Canonical
end
