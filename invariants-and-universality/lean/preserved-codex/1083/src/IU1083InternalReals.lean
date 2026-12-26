import IU1083CodeRealization

/-! The internal domain in the printed agreement statement is exactly
the relative power set of ω. Separate vertical sections and their
graph in this domain. -/
noncomputable section
namespace IU1083.FO.GroundTrace
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text Streams IU1082.Square
open InvariantsUniversality.JPCube (Cantor)
open scoped Classical
variable {M : Z} {n : ℕ}

theorem of_subset {y : Z} (h : y ⊆ ZFSet.omega) :
    real (fun i => decide (nat i ∈ y)) = y := by
  rw [real_cut _ (· ∈ y) (by simp)]
  apply ZFSet.ext
  intro z
  rw [mem_sep]
  exact ⟨And.right,fun p => ⟨h p,p⟩⟩

theorem domain_mem (b : Basic M) : reals M ∈ M := by
  obtain ⟨P,hp,k⟩ := b.power _ b.infinity
  suffices P = reals M by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [reals,mem_range]
  constructor
  · intro hz
    have hm := b.trans.mem_trans hz hp
    have e := of_subset ((k z hm).mp hz)
    exact ⟨⟨_,e.symm ▸ hm⟩,e⟩
  · rintro ⟨⟨x,hx⟩,rfl⟩
    apply (k _ hx).mpr
    intro t ht
    obtain ⟨i,rfl⟩ := mem_range.mp ht
    exact nat_omega _

def Section (M A x i : Z) := ∃ y ∈ M, pair i y ∈ A ∧ x ∈ y
def read (u : ℕ → Z) (x : Z) : Cantor := fun i => decide (x ∈ u i)

theorem section_def (A x i : Fin n) :
    Represented (fun M e => Section M (e A) (e x) (e i)) := by
  unfold Section
  apply Represented.some
  apply both
  · apply pairMem
  · apply member

theorem section_iff (b : Basic M) {u : ℕ → Z} (hu : graph u ∈ M) (x : Z) (i : ℕ) :
    Section M (graph u) x (nat i) ↔ read u x i = true := by
  simp [Section,read,mem_graph,graph_value b hu i]

theorem sectionAt : ∀ᶠ M in finiteZFC, ∀ u, graph u ∈ M → ∀ x ∈ M, real (read u x) ∈ M := by
  filter_upwards [basic,(section_def (n := 3) 2 1 0).sep] with M b s u hu x hx
  rw [real_cut _ _ (section_iff b hu x)]
  exact s _ ((nilIn.push hu).push hx) _ b.infinity

def SectionGraph (M A x z : Z) := ∀ i ∈ M, i ∈ z ↔ Number i ∧ Section M A x i

theorem sectionGraph_def (A x z : Fin n) :
    Represented (fun M e => SectionGraph M (e A) (e x) (e z)) := by
  unfold SectionGraph
  apply every
  apply equiv
  · apply member
  apply both
  · apply number_def
  · apply section_def

theorem sectionGraph_iff (b : Basic M) {u : ℕ → Z} (hu : graph u ∈ M)
    {x z : Z} (hz : z ∈ M) : SectionGraph M (graph u) x z ↔ z = real (read u x) := by
  rw [real_cut _ _ (section_iff b hu x)]
  have h (i : Z) : Number i ↔ i ∈ ZFSet.omega := by
    rw [omega_eq_nat_range]; exact mem_range.symm
  constructor
  · intro t
    apply ZFSet.ext
    intro i
    rw [mem_sep,← h]
    exact ⟨fun p => (t i (b.trans.mem_trans p hz)).mp p,
      fun p => (t i (b.trans.mem_trans ((h i).mp p.1) b.infinity)).mpr p⟩
  · rintro rfl i _
    rw [mem_sep,h]

theorem sections : ∀ᶠ M in finiteZFC, ∀ u, graph u ∈ M →
    restricted M (fun x => read u (real x)) ∈ M := by
  filter_upwards [basic,sectionAt,(sectionGraph_def (n := 3) 2 0 1).pairs] with M b t s u hu
  have hw := domain_mem b
  convert s _ (nilIn.push hu) _ hw _ hw using 1
  apply ZFSet.ext
  intro z
  rw [restricted,mem_range,mem_pairSep]
  constructor
  · rintro ⟨x,rfl⟩
    have h := t u hu _ x.property
    exact ⟨_,mem_reals x,_,mem_reals (E := M) ⟨_,h⟩,rfl,(sectionGraph_iff b hu h).mpr rfl⟩
  · rintro ⟨x,hx,y,hy,rfl,k⟩
    obtain ⟨w,rfl⟩ := mem_range.mp hx
    exact ⟨w,congrArg _ ((sectionGraph_iff b hu (b.trans.mem_trans hy hw)).mp k).symm⟩

end IU1083.FO.GroundTrace
