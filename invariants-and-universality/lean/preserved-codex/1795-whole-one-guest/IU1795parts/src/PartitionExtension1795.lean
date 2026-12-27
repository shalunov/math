import PartitionRestriction1795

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

def Extra (F₀ π d : S.{u}) :=
  ∃ x ∈ F₀, (∀ e ∈ π, x ∉ e) ∧ ∀ y, y ∈ d ↔ y.Equiv x

theorem extend (c : Frame V m) (hf : F₀ ∈ V) (sub : Normalize.sub s F₀)
    (hp : π ∈ V) (legal : Packing V n Θ S₀ T₀ w s π) :
    ∃ ρ ∈ V, Packing V n Θ S₀ T₀ w F₀ ρ ∧ Covers F₀ ρ ∧
      ∀ d, d ∈ ρ ↔ d ∈ π ∨ Extra F₀ π d := by
  classical
  obtain ⟨p,hp',r⟩ := c.power hf
  let t (d : S.{u}) := d ∈ π ∨
    ∃ x ∈ F₀, (∀ e ∈ π, x ∉ e) ∧ ∀ y ∈ F₀, y ∈ d ↔ y.Equiv x
  obtain ⟨ρ,hρ,u⟩ := separate c hp' t (((var c).mem (con c hp)).or
    ((con c hf).some (((con c hp).all ((var c).wk.mem (var c)).neg).and
      ((con c hf).all (((var c).mem (var c).wk.wk).bi ((var c).eq (var c).wk))))))
  have old (d) (hd : d ∈ π) : Normalize.sub d F₀ := fun _ h => sub _ ((legal.1 _ hd).1 _ h)
  have shape (d) : d ∈ ρ ↔ d ∈ π ∨ Extra F₀ π d := by
    rw [u]
    constructor
    · rintro ⟨z,h|⟨x,hx,a,b⟩⟩
      · exact .inl h
      have inc := PSet.subset_iff.mp ((r _ (c.down hp' z)).mp z)
      exact .inr ⟨x,hx,a,fun y => ⟨fun h => (b _ (inc h)).mp h,
        fun h => (b _ ((PSet.Mem.congr_left h).mpr hx)).mpr h⟩⟩
    rintro (h|⟨x,hx,a,b⟩)
    · exact ⟨(r _ (c.down hp h)).mpr (PSet.subset_iff.mpr (old _ h)),.inl h⟩
    obtain ⟨e,he,z⟩ := oneIn c hf hx
    have k : d.Equiv e := PSet.Mem.ext fun i => (b i).trans (z i).symm
    exact ⟨(r _ ((PSet.Mem.congr_left k).mpr he)).mpr (PSet.subset_iff.mpr fun _ h =>
      (PSet.Mem.congr_left ((b _).mp h)).mpr hx),.inr ⟨_,hx,a,fun _ _ => b _⟩⟩
  refine ⟨_,hρ,⟨?_,?_⟩,?_,shape⟩
  · intro d hd
    rcases (shape _).mp hd with h|⟨x,hx,_,b⟩
    · exact ⟨old _ h,(legal.1 _ h).2⟩
    exact ⟨fun _ h => (PSet.Mem.congr_left ((b _).mp h)).mpr hx,
      .inl fun _ h _ k => ((b _).mp h).trans ((b _).mp k).symm⟩
  · intro a ha b hb i l k
    rcases (shape _).mp ha with h|⟨x,_,r,t⟩ <;> rcases (shape _).mp hb with z|⟨y,_,q,u⟩
    · exact legal.2 _ h _ z _ l k
    · exact (q _ h ((PSet.Mem.congr_left ((u _).mp k)).mp l)).elim
    · exact (r _ z ((PSet.Mem.congr_left ((t _).mp l)).mp k)).elim
    have xy := ((t _).mp l).symm.trans ((u _).mp k)
    exact PSet.Mem.ext fun j => (t _).trans ((show j.Equiv x ↔ j.Equiv y from
      ⟨fun h => h.trans xy,fun h => h.trans xy.symm⟩).trans (u _).symm)
  intro x hx
  by_cases h : ∃ d ∈ π, x ∈ d
  · obtain ⟨d,hd,l⟩ := h
    exact ⟨_,(shape _).mpr (.inl hd),l⟩
  obtain ⟨e,_,z⟩ := oneIn c hf hx
  exact ⟨_,(shape _).mpr (.inr ⟨_,hx,fun _ v w => h ⟨_,v,w⟩,z⟩),(z _).mpr (.refl _)⟩

end IU1795.Ordinary.Parts
end
