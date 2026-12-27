import OrdinaryHosts1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

/-- A union name with exactly two levels of support. -/
def flatten (a : Name B) : Name B :=
  .sup (Σ i : a.idx, (a.item i).idx) (fun p => (a.item p.1).item p.2)
    (fun p => a.weight p.1 ⊓ (a.item p.1).weight p.2)

theorem flatten_mem (a x : Name B) :
    mem x (flatten a) = ⨆ y : Name B, mem y a ⊓ mem x y := by
  apply le_antisymm
  · refine iSup_le fun i => le_iSup_of_le (a.item i.1) (le_inf ?_ ?_)
    · exact inf_le_left.trans (inf_le_left.trans (le_iSup_of_le i.1
        (le_inf le_rfl (le_top.trans (beq_refl _).ge))))
    · exact le_iSup_of_le i.2 (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  refine iSup_le fun y => ?_
  unfold mem
  rw [iSup_inf_eq]
  refine iSup_le fun i => ?_
  have h : beq y (a.item i) ⊓ mem x y ≤ mem x (a.item i) :=
    mem_congr_set ((beq_iff _ _).le.trans inf_le_left)
  refine (le_inf (inf_le_left.trans inf_le_left)
    ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans h)).trans ?_
  unfold mem
  rw [inf_iSup_eq]
  exact iSup_le fun j => le_iSup_of_le ⟨i,j⟩
    (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right))

theorem flatten_truth (a x : Name B) :
    Truth (mem x (flatten a)) (fun M G => ∃ y : Name B, Own M y ∧ In G y a ∧ In G x y) := by
  rw [flatten_mem]
  exact Truth.some fun _ => (Truth.atom _).and (Truth.atom _)

def UnionClosure (V : S.{u}) :=
  ∀ a ∈ V, ∃ b ∈ V, ∀ x, x ∈ b ↔ ∃ y ∈ a, x ∈ y

theorem unions (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ (G : Generic M B) (m : Interpretation G κ θ)
      (V : S.{u}), Frame V m → UnionClosure V := by
  have law := diagonal fun a : Name B => (own (flatten a)).and
    (diagonal fun x => flatten_truth a x)
  filter_upwards [law] with M op G m V c a ha
  obtain ⟨u,hu⟩ := c.name ha
  obtain ⟨o,f⟩ := op u hu.choose
  have r := Full.ref m o
  have h := c.inside r
  refine ⟨_,h,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := c.name (c.down h hx)
    obtain ⟨y,hy,i,j⟩ := (f z hz.choose G).mp ((Full.member m hz r).mpr hx)
    exact ⟨_,(Full.member m (Full.ref m hy) hu).mp i,(Full.member m hz (Full.ref m hy)).mp j⟩
  rintro ⟨y,hy,hx⟩
  obtain ⟨v,hv⟩ := c.name (c.down ha hy)
  obtain ⟨z,hz⟩ := c.name (c.down (c.down ha hy) hx)
  exact (Full.member m hz r).mp ((f z hz.choose G).mpr
    ⟨v,hv.choose,(Full.member m hv hu).mpr hy,(Full.member m hz hv).mpr hx⟩)

end IU1795.Ordinary.Weight
end
