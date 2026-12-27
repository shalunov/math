import IU1077BankChords
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem site_terminal (a : D.Address) : D.port (D.site a) ∈ D.ends := by
  rcases a with ⟨u,j⟩|k
  · rw [site,D.rim_read]
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨D.tile u,D.tile_mem u,?_⟩
    fin_cases j <;> simp [MarkedFace.rim]
  rw [site,D.border_read]
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨_,List.mem_reverse.mpr (D.boundary.get_mem (D.borderIndex k)),rfl⟩)

theorem site_free (a : D.Address) : D.FreeOcc (D.site a) := by
  intro j e
  cases D.functional e.entry (D.end_entry (D.site_terminal a))

theorem from_front (u : D.Face) {i : D.Occ} (h : D.port i ∈ (D.tile u).front) :
    D.StemOcc i := by
  obtain ⟨t,ht⟩ := List.get_of_mem h
  exact ⟨u,t,.inl (D.port_injective (ht.symm.trans (D.front_read u t).symm))⟩

theorem from_rear (u : D.Face) {i : D.Occ} (h : D.port i ∈ turn (D.tile u).rear) :
    D.StemOcc i := by
  obtain ⟨b,hb,he⟩ := List.mem_map.mp h
  obtain ⟨t,rfl⟩ := List.get_of_mem (List.mem_reverse.mp hb)
  let s : D.Along u := ⟨t.val,by rw [← D.rear_width]; exact t.isLt⟩
  exact ⟨u,s,.inr (D.port_injective (he.symm.trans (D.rear_read u s).symm))⟩

theorem from_rim (u : D.Face) {i : D.Occ} (h : D.port i ∈ (D.tile u).rim) :
    ∃ a, i = D.site a := by
  have make (j : Fin 3) (hj : D.port i = (D.tile u).edge j) : ∃ a, i = D.site a :=
    ⟨.inl (u,j),D.port_injective (hj.trans (D.rim_read u j).symm)⟩
  simp only [MarkedFace.rim,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · exact make 0 h
  · exact make 1 h
  exact make 2 h

theorem from_border {i : D.Occ} (h : D.port i ∈ turn D.boundary) : ∃ a, i = D.site a := by
  obtain ⟨b,hb,he⟩ := List.mem_map.mp h
  obtain ⟨t,rfl⟩ := List.get_of_mem (List.mem_reverse.mp hb)
  let k : Fin D.perimeter.length := ⟨t.val,by rw [D.border_size]; exact t.isLt⟩
  exact ⟨.inr k,D.port_injective (he.symm.trans (D.border_read k).symm)⟩

/-- Exhaustion uses membership at each absolute occurrence and injectivity
of the ordered list of ports. Repeated labels play no role. -/
theorem stem_or_site (i : D.Occ) : D.StemOcc i ∨ ∃ a, i = D.site a := by
  have h : D.port i ∈ D.ports := D.ports.get_mem i
  rcases List.mem_append.mp h with h|h
  · obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp h
    obtain ⟨u,rfl⟩ := List.get_of_mem hb
    rcases List.mem_append.mp he with h|h
    · rcases List.mem_append.mp h with h|h
      · exact .inl (D.from_front u h)
      exact .inr (D.from_rim u h)
    exact .inl (D.from_rear u h)
  exact .inr (D.from_border h)

theorem free_iff_site (i : D.Occ) : D.FreeOcc i ↔ ∃! a, i = D.site a := by
  constructor
  · intro hi
    rcases D.stem_or_site i with h|⟨a,rfl⟩
    · obtain ⟨j,hj⟩ := (D.bank_domain i).mpr h
      exact (hi j hj).elim
    exact ⟨a,rfl,fun b he => D.site_injective he.symm⟩
  rintro ⟨a,rfl,_⟩
  exact D.site_free a

def siteEquiv : D.Address ≃ {i : D.Occ // D.FreeOcc i} :=
  Equiv.ofBijective (fun a => ⟨D.site a,D.site_free a⟩) (by
    constructor
    · intro a b e
      exact D.site_injective (congrArg Subtype.val e)
    rintro ⟨i,hi⟩
    obtain ⟨a,ha,_⟩ := (D.free_iff_site i).mp hi
    exact ⟨a,Subtype.ext ha.symm⟩)

/-- The partial matching is defined by actual occurrence chords. -/
def bankMate (i : D.Occ) : Option D.Occ := by
  classical
  exact if h : ∃ j, D.BankStep i j then some h.choose else none

theorem bank_some (i j : D.Occ) : D.bankMate i = some j ↔ D.BankStep i j := by
  unfold bankMate
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun e => h.choose_spec.unique e⟩
  rename_i h
  exact iff_of_false (by simp) (fun e => h ⟨j,e⟩)

theorem bank_partial (i j : D.Occ) (e : D.bankMate i = some j) :
    i ≠ j ∧ D.bankMate j = some i :=
  ⟨((D.bank_some i j).mp e).ne,(D.bank_some j i).mpr ((D.bank_some i j).mp e).symm⟩

theorem bank_defined (i : D.Occ) : (∃ j, D.bankMate i = some j) ↔ D.StemOcc i := by
  simp only [D.bank_some,D.bank_domain]

theorem bank_none (i : D.Occ) : D.bankMate i = none ↔ ∃! a, i = D.site a := by
  rw [← D.free_iff_site]
  unfold FreeOcc
  simp only [← D.bank_some]
  cases D.bankMate i <;> simp

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
