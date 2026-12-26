import MBV.BdRoot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 460000
noncomputable section
universe u
namespace MixedBV.Wood.Orientation
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
variable {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
    {c d : PosetRO P} {r x y z : DeltaCount.Stage ρ}
    {T : Finset (DeltaCount.Stage ρ)}

/-- A finite simple path with every edge true on the same piece.
The last index is the finite set of vertices visited. -/
inductive Path (G : BooleanSimpleGraph B V) (c : B) (r : V) : V → Finset V → Prop
  | start : Path G c r r {r}
  | next {x y : V} {T : Finset V} :
    Path G c r x T → y ∉ T → c ≤ G.bit x y → Path G c r y (insert y T)

namespace Path

theorem source (p : Path G c r x T) : r ∈ T := by
  induction p with
  | start => simp
  | next _ _ _ ih => exact Finset.mem_insert_of_mem ih

theorem target (p : Path G c r x T) : x ∈ T := by
  cases p with
  | start => simp
  | next => exact Finset.mem_insert_self _ _

theorem restrict (p : Path G c r x T) (h : d ≤ c) : Path G d r x T := by
  induction p with
  | start => exact .start
  | next _ out edge ih => exact .next ih out (h.trans edge)

theorem prefix_to (p : Path G c r x T) (hy : y ∈ T) :
    ∃ S : Finset V, S ⊆ T ∧ Path G c r y S := by
  induction p with
  | start =>
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨_,Finset.Subset.refl _,.start⟩
  | @next x z U p out edge ih =>
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact ⟨_,Finset.Subset.refl _,.next p out edge⟩
    obtain ⟨S,sub,a⟩ := ih h
    exact ⟨S,fun _ hs => Finset.mem_insert_of_mem (sub hs),a⟩

theorem before (p : Path G c r x T) (hy : y ∈ T) (ne : y ≠ x) :
    ∃ S : Finset V, Path G c r y S ∧ x ∉ S := by
  cases p with
  | start => exact (ne (Finset.mem_singleton.mp hy)).elim
  | next p out _ =>
    obtain ⟨S,sub,q⟩ := p.prefix_to ((Finset.mem_insert.mp hy).resolve_left ne)
    exact ⟨S,q,fun h => out (sub h)⟩

/-- Joining paths may revisit a vertex. At a revisit retain the prefix
through its previous occurrence. -/
theorem walk (p : Path G c r x T) (e : c ≤ G.bit x y) :
    ∃ S : Finset V, S ⊆ insert y T ∧ Path G c r y S := by
  by_cases h : y ∈ T
  · obtain ⟨S,sub,q⟩ := p.prefix_to h
    exact ⟨S,fun _ hs => Finset.mem_insert_of_mem (sub hs),q⟩
  exact ⟨_,Finset.Subset.refl _,.next p h e⟩

theorem join {U : Finset V} (p : Path G c r x T) (q : Path G c x y U) :
    ∃ S : Finset V, S ⊆ T ∪ U ∧ Path G c r y S := by
  induction q with
  | start => exact ⟨T,fun _ h => Finset.mem_union.mpr (Or.inl h),p⟩
  | @next s t U q _ edge ih =>
    obtain ⟨S,sub,path⟩ := ih
    obtain ⟨A,ha,pa⟩ := path.walk edge
    refine ⟨A,?_,pa⟩
    intro u hu
    rcases Finset.mem_insert.mp (ha hu) with rfl|h
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
    exact Finset.mem_union.mpr ((Finset.mem_union.mp (sub h)).imp_right
      (fun m => Finset.mem_insert_of_mem m))

theorem reverse (p : Path G c r x T) :
    ∃ S : Finset V, S ⊆ T ∧ Path G c x r S := by
  induction p with
  | start => exact ⟨_,Finset.Subset.refl _,.start⟩
  | @next s t U q out edge ih =>
    obtain ⟨S,sub,a⟩ := ih
    have e : c ≤ G.bit t s := edge.trans_eq (G.symm _ _)
    obtain ⟨A,ha,pa⟩ := (Path.start (G := G) (c := c) (r := t)).walk e
    obtain ⟨L,hl,pl⟩ := pa.join a
    refine ⟨L,?_,pl⟩
    intro z hz
    rcases Finset.mem_union.mp (hl hz) with h|h
    · rcases Finset.mem_insert.mp (ha h) with rfl|h'
      · exact Finset.mem_insert_of_mem q.target
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h'))
    exact Finset.mem_insert_of_mem (sub h)

theorem end_neighbor (p : Path G c r x T) (ne : r ≠ x) :
    ∃ v ∈ T, c ≤ G.bit x v := by
  cases p with
  | start => exact (ne rfl).elim
  | @next s _ _ q _ e =>
    exact ⟨s,Finset.mem_insert_of_mem q.target,e.trans_eq (G.symm _ _)⟩

theorem internal (p : Path G c r x T) (hy : y ∈ T) (hr : y ≠ r) (hx : y ≠ x) :
    ∃ v ∈ T, ∃ w ∈ T, v ≠ w ∧ c ≤ G.bit y v ∧ c ≤ G.bit y w := by
  induction p with
  | start => exact (hx (Finset.mem_singleton.mp hy)).elim
  | @next s t U q out edge ih =>
    have m : y ∈ U := (Finset.mem_insert.mp hy).resolve_left hx
    rcases eq_or_ne y s with rfl|hne
    · obtain ⟨v,hv,e⟩ := q.end_neighbor hr.symm
      exact ⟨v,Finset.mem_insert_of_mem hv,t,Finset.mem_insert_self _ _,
        fun h => out (h ▸ hv),e,edge⟩
    obtain ⟨v,hv,w,hw,n,h1,h2⟩ := ih m hne
    exact ⟨v,Finset.mem_insert_of_mem hv,w,Finset.mem_insert_of_mem hw,n,h1,h2⟩

#print axioms source
#print axioms target
#print axioms restrict
#print axioms prefix_to
#print axioms before
#print axioms walk
#print axioms join
#print axioms reverse
#print axioms end_neighbor
#print axioms internal
end Path
end MixedBV.Wood.Orientation
end
