import ActiveBlocks1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Parts
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ π ρ : S.{u}} {D₁ : DomainsOn V O Θ K}

def TracePart (s e d : S.{u}) := ∀ x, x ∈ d ↔ x ∈ s ∧ x ∈ e

def Traces (s π ρ : S.{u}) :=
  (∀ d ∈ ρ, ∃ e ∈ π, TracePart s e d) ∧ ∀ e ∈ π, ∃ d ∈ ρ, TracePart s e d

theorem restrict (c : Frame V m) (hs : s ∈ V) (sub : Normalize.sub s F₀)
    (hp : π ∈ V) (legal : Packing V n Θ S₀ T₀ w F₀ π) (cover : Covers F₀ π) :
    ∃ ρ ∈ V, Packing V n Θ S₀ T₀ w s ρ ∧ Covers s ρ ∧ Traces s π ρ := by
  obtain ⟨p,hp',r⟩ := c.power hs
  let t (d : S.{u}) := ∃ e ∈ π, ∀ x ∈ s, x ∈ d ↔ x ∈ e
  obtain ⟨ρ,hρ,u⟩ := separate c hp' t ((con c hp).some ((con c hs).all
    (((var c).mem (var c).wk.wk).bi ((var c).mem (var c).wk))))
  have get (d) (hd : d ∈ ρ) : ∃ e ∈ π, TracePart s e d := by
    obtain ⟨h,e,he,q⟩ := (u _).mp hd
    have a := PSet.subset_iff.mp ((r _ (c.down hρ hd)).mp h)
    exact ⟨_,he,fun x => ⟨fun z => ⟨a z,(q _ (a z)).mp z⟩,
      fun ⟨l,v⟩ => (q _ l).mpr v⟩⟩
  have put (e) (he : e ∈ π) : ∃ d ∈ ρ, TracePart s e d := by
    obtain ⟨d,hd,q⟩ := separate c hs (fun x => x ∈ e) ((var c).mem (con c (c.down hp he)))
    exact ⟨_,(u _).mpr ⟨(r _ hd).mpr (PSet.subset_iff.mpr fun _ h => ((q _).mp h).1),
      _,he,fun x hx => (q x).trans (and_iff_right hx)⟩,q⟩
  refine ⟨_,hρ,⟨?_,?_⟩,?_,get,put⟩
  · intro d hd
    obtain ⟨e,he,q⟩ := get _ hd
    exact ⟨fun _ h => ((q _).mp h).1,partDown (legal.1 _ he).2 (fun _ h => ((q _).mp h).2)⟩
  · intro a ha b hb x h k
    obtain ⟨e,he,q⟩ := get _ ha
    obtain ⟨d,hd,l⟩ := get _ hb
    have z := legal.2 _ he _ hd _ ((q _).mp h).2 ((l _).mp k).2
    exact PSet.Mem.ext fun i => (q i).trans ((and_congr Iff.rfl
      (PSet.Mem.congr_right z)).trans (l i).symm)
  intro x hx
  obtain ⟨e,he,h⟩ := cover _ (sub _ hx)
  obtain ⟨d,hd,q⟩ := put _ he
  exact ⟨_,hd,(q _).mpr ⟨hx,h⟩⟩

end IU1795.Ordinary.Parts
end
