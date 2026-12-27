import CohenPresentation1794

/-! The limit of the finite power cardinals is itself an old initial ordinal, and it remains initial for the Cohen specialization. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}
variable {Θ : Obj.{u}}

theorem BethOmega.initial (b : BethOmega V M Θ) (d : Ground V) : SetInitial V Θ := by
  obtain ⟨u,t,_,r⟩ := b
  intro i hi le
  obtain ⟨n,h⟩ := t.limit i hi
  have next : ∃ m, i ∈ u (m+1) := by
    cases n with
    | succ m => exact ⟨m,h⟩
    | zero =>
      obtain ⟨n,w⟩ := t.limit _ (t.inside 0)
      cases n with
      | zero => exact (PSet.mem_wf.irrefl.irrefl _ w).elim
      | succ m => exact ⟨m,(t.ordinal.element (t.inside _)).trans w h⟩
  obtain ⟨j,ij⟩ := next
  have hv := d.trans t.ground (t.inside (j+1))
  have sub : u (j+1) ⊆ Θ := PSet.subset_iff.mpr fun _ h' => t.ordinal.trans (t.inside _) h'
  exact (r j).1 _ ij (d.compose hv t.ground (d.trans t.ground hi)
    (d.inclusion hv t.ground sub) le)

theorem CohenBits.bound_initial (c : CohenBits V K omegaCode H k v w)
    (p : Producer V C R g (regular (Add κ)) k) (hk : K ∈ V) (un : omegaCode ∈ M)
    (b : BethOmega V M Θ) : SetInitial (byNames V C g) Θ := by
  obtain ⟨ht,ord,mt,_⟩ := b.properties p.context.d
  exact c.preserve p hk ht ord (ord.trans mt un) (b.initial p.context.d)

end IU1794.Extension.Internal.Ordinary.Total
end
