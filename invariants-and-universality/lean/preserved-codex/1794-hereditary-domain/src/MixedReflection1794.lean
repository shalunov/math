import AllMixedNames1794

/-! Extend atomic reflection to mixed names with ground condition expansions.
The raw condition-pair name direction has no such extra hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {m n x' y' : Name B}

def Supported (e : Presentation P B) (k : P → Obj.{u}) (V : Obj.{u}) (n : Name B) :=
  GroundTree e k V n ∨ pack e k (splitWeights e n) ∈ V

theorem Supported.lift (d : DenseImages e) (g : Obj.{u}) (h : Supported e k V n) :
    ∃ t : Name B, GroundTree e k V t ∧ beq t n = ⊤ ∧
      (interpret e k g t).Equiv (interpret e k g n) := by
  rcases h with h|h
  · exact ⟨_,h,beq_refl _,.refl _⟩
  · exact ⟨_,⟨principal_split _ _,h⟩,split_eq d _,interpret_split _ _ _ _⟩

theorem transport_eq (hx : beq x' m = ⊤) (hy : beq y' n = ⊤) : beq x' y' = beq m n := by
  have f {a b c d : Name B} (h : beq a b = ⊤) (t : beq c d = ⊤) : beq a c ≤ beq b d := by
    refine (le_inf ?_ (le_top.trans t.ge)).trans (beq_trans b c d)
    exact (le_inf (le_top.trans ((beq_symm b a).trans h).ge) le_rfl).trans (beq_trans b a c)
  exact le_antisymm (f hx hy) (f ((beq_symm _ _).trans hx) ((beq_symm _ _).trans hy))

theorem transport_mem (hx : beq x' m = ⊤) (hy : beq y' n = ⊤) : mem x' y' = mem m n := by
  have f {a b c d : Name B} (h : beq a b = ⊤) (t : beq c d = ⊤) : mem a c ≤ mem b d := by
    have ht : ⊤ ≤ sub c d := t.ge.trans ((beq_iff _ _).le.trans inf_le_left)
    exact (le_inf le_top ((le_inf (le_top.trans h.ge) le_rfl).trans
      (mem_congr_item a b c))).trans (mem_congr_set ht)
  exact le_antisymm (f hx hy) (f ((beq_symm _ _).trans hx) ((beq_symm _ _).trans hy))

namespace Context
variable (l : Context V C R g e k)
include l

theorem mixed_atoms (d : DenseImages e) (hm : Supported e k V m) (hn : Supported e k V n) :
    (selected e k g (beq m n) ↔ (interpret e k g m).Equiv (interpret e k g n)) ∧
    (selected e k g (mem m n) ↔ interpret e k g m ∈ interpret e k g n) := by
  obtain ⟨s,hs,bs,es⟩ := hm.lift d g
  obtain ⟨t,ht,bt,et⟩ := hn.lift d g
  rw [← transport_eq bs bt,← transport_mem bs bt,(l.atoms hs ht).1,(l.atoms hs ht).2]
  exact ⟨⟨fun h => es.symm.trans (h.trans et),fun h => es.trans (h.trans et.symm)⟩,
    (PSet.Mem.congr_left es).trans (PSet.Mem.congr_right et)⟩

theorem supported_range (d : DenseImages e) (z : Obj.{u}) :
    z ∈ byNames V C g ↔ ∃ n : Name B, Supported e k V n ∧ z.Equiv (interpret e k g n) := by
  rw [full_range l.o l.ref l.gen]
  constructor
  · exact fun ⟨n,h,t⟩ => ⟨n,.inl h,t⟩
  · rintro ⟨n,h,t⟩
    obtain ⟨u,v,_,w⟩ := h.lift d g
    exact ⟨_,v,t.trans w.symm⟩

theorem cartesian_value (m n : Name B) :
    Cartesian (interpret e k g m) (interpret e k g n) (interpret e k g (product m n)) := by
  intro z
  rw [interpret_mem]
  constructor
  · rintro ⟨⟨i,j⟩,h,ez⟩
    obtain ⟨hi,hj⟩ := (l.hit_inf _ _).mp h
    exact ⟨_,(interpret_mem _ _ _ _ _).mpr ⟨i,hi,.refl _⟩,
      _,(interpret_mem _ _ _ _ _).mpr ⟨j,hj,.refl _⟩,ez.trans (value_pair e k l.gen l.o _ _)⟩
  · rintro ⟨a,ha,b,hb,ez⟩
    obtain ⟨i,hi,ei⟩ := (interpret_mem _ _ _ _ _).mp ha
    obtain ⟨j,hj,ej⟩ := (interpret_mem _ _ _ _ _).mp hb
    exact ⟨(i,j),(l.hit_inf _ _).mpr ⟨hi,hj⟩,
      (ez.trans (pairSet_congr ei ej)).trans (value_pair e k l.gen l.o _ _).symm⟩

theorem powers_test (hm : GroundTree e k V m) (hn : GroundTree e k V n) :
    selected e k g (mem m (Internal.powers n)) ↔ interpret e k g m ⊆ interpret e k g n := by
  obtain ⟨_,_,L,ha,hb⟩ := l.bound hm.2 hn.2
  rw [mem_powers,L.sub_truth hm.1 hn.1 ha hb,PSet.subset_iff]
  have hi (i : m.idx) := L.atom_mem (principal_at hm.1 i).2 hn.1
    (child_mem L.tr ha hm.1 i) hb
  constructor
  · intro h z hz
    obtain ⟨i,h',ez⟩ := (interpret_mem _ _ _ _ _).mp hz
    exact (PSet.Mem.congr_left ez).mpr ((hi i).mp (h i h'))
  · exact fun h i w => (hi i).mpr (h ((interpret_mem _ _ _ _ _).mpr ⟨i,w,.refl _⟩))

end Context

end IU1794.Extension.Internal.Ordinary.Total
end
