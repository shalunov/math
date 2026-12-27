import WeightInduction1794

/-! Compare old initial ordinals without using ambient cardinals. The successor operation is the actual internal power cardinal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

theorem OrdinalDomain.sub_or_mem (d : OrdinalDomain a) (e : OrdinalDomain b) :
    a ⊆ b ∨ b ∈ a := by
  by_cases le : a ⊆ b
  · exact .inl le
  have miss : ∃ x ∈ a, x ∉ b := by
    by_contra! h
    exact le (PSet.subset_iff.mpr fun _ t => h _ t)
  obtain ⟨x,⟨hx,h⟩,u⟩ := PSet.mem_wf.has_min {x : Obj.{u} | x ∈ a ∧ x ∉ b} miss
  have s (z) (t : z ∈ x) : z ∈ b := by
    by_contra n
    exact u _ ⟨d.trans hx t,n⟩ t
  have r (z) (t : z ∈ b) : z ∈ x := by
    by_contra n
    obtain ⟨y,⟨hy,p⟩,v⟩ := PSet.mem_wf.has_min {y : Obj.{u} | y ∈ b ∧ y ∉ x}
      ⟨_,t,n⟩
    have l (w) (m : w ∈ y) : w ∈ x := by
      by_contra i
      exact v _ ⟨e.trans hy m,i⟩ m
    have eq : x.Equiv y := by
      apply PSet.Mem.ext
      intro w
      refine ⟨fun m => ?_,l w⟩
      rcases e.linear _ (s _ m) _ hy with f|f|f
      · exact f
      · exact (p ((PSet.Mem.congr_left f).mp m)).elim
      · exact (p ((d.element hx).trans m f)).elim
    exact h ((PSet.Mem.congr_left eq).mpr hy)
  exact .inr ((PSet.Mem.congr_left (PSet.Mem.ext fun z => ⟨s z,r z⟩)).mp hx)

theorem Ground.bij_reverse (d : Ground V) (ha : a ∈ V) (hb : b ∈ V)
    (h : SetBijection V a b) : SetAtMost V a b := by
  obtain ⟨F,hf,fn,_,inj⟩ := h
  apply d.map_bound hb ha (fun x y => pairSet y x ∈ F)
  · unfold Binary;ground_formula
  · exact fun _ _ _ _ ex ey => (PSet.Mem.congr_left (pairSet_congr ey ex)).mp
  · exact inj
  · exact fun _ hx => (fn.2 _ hx).1

def IsPowerOrdinal (V a b : Obj.{u}) :=
  SetInitial V b ∧ ∃ S ∈ V, FullSubsets V a S ∧ SetBijection V b S

theorem Ground.below_limit (d : Ground V) (s : SingularData V K M)
    (ha : a ∈ K) (hb : b ∈ V) (ob : OrdinalDomain b) (p : IsPowerOrdinal V a b) : b ∈ K := by
  obtain ⟨ib,_,ht,t,bj⟩ := p
  obtain ⟨_,hu,u,_,hi,h⟩ := s.limit _ ha
  have sub := PSet.subset_iff.mpr (fun x hx =>
    (u x (d.trans ht hx)).mpr ((t x (d.trans ht hx)).mp hx))
  have le := d.compose hb ht hu (d.bij_reverse hb ht bj) (d.inclusion ht hu sub)
  rcases s.ordinal.sub_or_mem ob with k|k
  · exact (ib _ (PSet.subset_iff.mp k hi)
      (d.compose hb hu (d.trans s.ground hi) le h)).elim
  · exact k

def tick (n : ℕ) : Obj.{u} := ordPreset (n : Ordinal.{u+1})

theorem ticks (x : Obj.{u}) : x ∈ omegaCode ↔ ∃ n, x.Equiv (tick.{u} n) := by
  unfold omegaCode tick
  rw [ord_aleph0,ordinal_member]
  constructor
  · rintro ⟨_,h,e⟩
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h
    exact ⟨_,e⟩
  · rintro ⟨n,h⟩
    exact ⟨_,Ordinal.lt_omega0.mpr ⟨n,rfl⟩,h⟩

theorem tick_in (n : ℕ) : tick.{u} n ∈ omegaCode := (ticks _).mpr ⟨n,.refl _⟩

end IU1794.Extension.Internal.Ordinary.Total
end
