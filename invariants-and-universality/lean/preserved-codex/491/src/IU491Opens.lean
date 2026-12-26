import IU491Arithmetic

/-! Canonical open codes. A bit records inclusion of a whole cylinder.
Compactness turns inclusion in a generated open into a first-order test. -/
namespace InvariantsUniversality.JPCube.Effective

open Set JP491EffectiveSeparation Computable
abbrev W := List Bool
abbrev Space := Set Cantor

def pad (u : W) : Cantor := fun i => (u[i]?).getD false

theorem pad_mem (u : W) : pad u ∈ cyl u := PiNat.self_mem_cylinder _ _

theorem cylOpen (u : W) : IsOpen (cyl u) :=
  PiNat.isOpen_cylinder _ _ _

theorem cylClosed (u : W) : IsClosed (cyl u) := by
  rw [cyl, PiNat.cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_singleton

theorem cylWord (x : Cantor) (n : ℕ) : cyl (word x n) = PiNat.cylinder x n := by
  have len : (word x n).length = n := by simp [word]
  unfold cyl
  rw [len]
  ext y
  simp only [PiNat.mem_cylinder_iff]
  have e (i : ℕ) (hi : i < n) : ((word x n)[i]?).getD false = x i := by
    rw [List.getElem?_eq_getElem (len.symm ▸ hi : i < (word x n).length)]
    simp [word]
  exact ⟨fun h i hi => (h i hi).trans (e i hi), fun h i hi => (h i hi).trans (e i hi).symm⟩

theorem memWord (x : Cantor) (n : ℕ) : x ∈ cyl (word x n) := by
  rw [cylWord]
  exact PiNat.self_mem_cylinder _ _

theorem pref_of_mem {x : Cantor} {u : W} {n : ℕ} (h : x ∈ cyl u) (hle : u.length ≤ n) :
    u <+: word x n := by
  refine List.prefix_iff_getElem.mpr ⟨by simpa [word], ?_⟩
  intro i hi
  have e := PiNat.mem_cylinder_iff.mp h i hi
  simpa [word, List.getElem?_eq_getElem hi] using e.symm

theorem cylAnti {u v : W} (h : u <+: v) : cyl v ⊆ cyl u := by
  intro x hx i hi
  have hi' := hi.trans_le h.length_le
  rw [hx i hi']
  dsimp only
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
  exact congrArg (fun b => (some b).getD false) (h.getElem hi).symm

def gen (p : W → Prop) : Space := {x | ∃ u, p u ∧ x ∈ cyl u}

theorem gen_open (p : W → Prop) : IsOpen (gen p) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨u, hu, hx⟩
  exact ⟨cyl u, fun _ hy => ⟨u, hu, hy⟩, cylOpen u, hx⟩

theorem gen_covers {U : Space} (ho : IsOpen U) : gen (fun u => cyl u ⊆ U) = U := by
  ext x
  constructor
  · rintro ⟨_, h, hu⟩
    exact h hu
  · intro hx
    obtain ⟨n, _, h⟩ := exists_prefix ho hx 0
    exact ⟨word x n, by simpa only [cylWord], memWord x n⟩

theorem cover_gen (p : W → Prop) (w : W) :
    cyl w ⊆ gen p ↔ ∃ n, w.length ≤ n ∧
      ∀ v : W, v.length = n → w <+: v → ∃ u, p u ∧ u <+: v := by
  constructor
  · intro h
    let U := fun n => gen (fun u => p u ∧ u.length ≤ n)
    have mono : Monotone U := by
      rintro i j hij x ⟨u, ⟨hp, hl⟩, hu⟩
      exact ⟨u, ⟨hp, hl.trans hij⟩, hu⟩
    have hu : cyl w ⊆ ⋃ i, U i := by
      intro x hx
      obtain ⟨u, hp, he⟩ := h hx
      exact mem_iUnion.mpr ⟨u.length, u, ⟨hp, le_rfl⟩, he⟩
    obtain ⟨n, hn⟩ := (cylClosed w).isCompact.elim_directed_cover U (fun _ => gen_open _) hu
      mono.directed_le
    refine ⟨max w.length n, le_max_left _ _, ?_⟩
    intro v hv hw
    obtain ⟨u, ⟨hp, hl⟩, hx⟩ := hn (cylAnti hw (pad_mem v))
    have len : u.length ≤ v.length := hv.symm ▸ hl.trans (le_max_right _ _)
    refine ⟨u, hp, List.prefix_iff_getElem.mpr ⟨len, ?_⟩⟩
    intro i hi
    have e := PiNat.mem_cylinder_iff.mp hx i hi
    simpa [pad, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hi.trans_le len)]
      using e.symm
  · rintro ⟨n, hn, H⟩ x hx
    obtain ⟨u, hp, hu⟩ := H (word x n) (by simp [word]) (pref_of_mem hx hn)
    exact ⟨u, hp, cylAnti hu (memWord x n)⟩

theorem cover_exterior (U : Space) (ho : IsOpen U) (w : W) :
    cyl w ⊆ interior Uᶜ ↔ ∀ v : W, w <+: v → ¬cyl v ⊆ U := by
  constructor
  · intro h v hp hv
    exact interior_subset (h (cylAnti hp (pad_mem v))) (hv (pad_mem v))
  · intro h
    apply interior_maximal _ (cylOpen w)
    intro x hx hu
    obtain ⟨n, hn, e⟩ := exists_prefix ho hu w.length
    exact h _ (pref_of_mem hx hn) (by rwa [cylWord])

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem Ar.pref {u v : α → W} (hu : Computable u) (hv : Computable v) :
    Ar (fun _ x => u x <+: v x) := by
  simp_rw [List.prefix_iff_eq_take]
  exact Ar.eq hu (Primrec.list_take.to_comp.comp (list_length.comp hu) hv)

structure AO (U : RealVar → α → Space) : Prop where
  op : ∀ r x, IsOpen (U r x)
  cov : Ar (fun r (z : α × W) => cyl z.2 ⊆ U r z.1)

namespace AO
variable {U V : RealVar → α → Space}

theorem congr (h : AO U) (e : ∀ r x, U r x = V r x) : AO V :=
  (show U = V from funext fun r => funext (e r)) ▸ h

theorem sub {f : β → α} (h : AO U) (hf : Computable f) :
    AO (fun r x => U r (f x)) :=
  ⟨fun r x => h.op r (f x), h.cov.sub ((hf.comp fst).pair snd)⟩

theorem subst {f : RealVar → β → α} (h : AO U) (hf : Fn f) :
    AO (fun r x => U r (f r x)) :=
  ⟨fun r x => h.op r (f r x), ((hf.sub fst).pair (.lift snd)).subst h.cov⟩

theorem generated {p : RealVar → α → W → Prop}
    (hp : Ar (fun r (z : α × W) => p r z.1 z.2)) :
    AO (fun r x => gen (p r x)) := by
  refine ⟨fun _ _ => gen_open _, ?_⟩
  simp_rw [cover_gen]
  apply Ar.ex
  refine (Ar.le (list_length.comp (snd.comp fst)) snd).conj ?_
  apply Ar.all
  refine (Ar.eq (list_length.comp snd) (snd.comp fst)).imp ?_
  refine (Ar.pref (snd.comp (fst.comp fst)) snd).imp ?_
  apply Ar.ex
  exact (hp.sub ((fst.comp (fst.comp (fst.comp fst))).pair snd)).conj
    (Ar.pref snd (snd.comp fst))

theorem cyl {f : α → W} (hf : Computable f) : AO (fun _ x => JP491EffectiveSeparation.cyl (f x)) := by
  refine (generated (p := fun _ x u => u = f x) (Ar.eq snd (hf.comp fst))).congr ?_
  intro r x
  ext y
  simp [gen]

theorem inter (h : AO U) (g : AO V) : AO (fun r x => U r x ∩ V r x) :=
  ⟨fun r x => (h.op r x).inter (g.op r x),
   (h.cov.conj g.cov).equiv fun _ _ => subset_inter_iff.symm⟩

theorem union (h : AO U) (g : AO V) : AO (fun r x => U r x ∪ V r x) := by
  refine (generated (p := fun r x u => JP491EffectiveSeparation.cyl u ⊆ U r x ∨
    JP491EffectiveSeparation.cyl u ⊆ V r x) (h.cov.disj g.cov)).congr ?_
  intro r x
  conv => rhs; rw [← gen_covers (h.op r x), ← gen_covers (g.op r x)]
  ext y
  simp only [gen, mem_ofPred_eq, mem_union, or_and_right, exists_or]

theorem sup {T : RealVar → α → β → Space}
    (h : AO (fun r (z : α × β) => T r z.1 z.2)) :
    AO (fun r x => ⋃ i, T r x i) := by
  refine (generated (p := fun r x u => ∃ i, JP491EffectiveSeparation.cyl u ⊆ T r x i) ?_).congr ?_
  · apply Ar.ex
    exact h.cov.sub (((fst.comp fst).pair snd).pair (snd.comp fst))
  · intro r x
    ext y
    constructor
    · rintro ⟨u, ⟨i, hi⟩, hu⟩
      exact mem_iUnion.mpr ⟨i, hi hu⟩
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      obtain ⟨n, _, e⟩ := exists_prefix (h.op r (x,i)) hi 0
      exact ⟨word y n, ⟨i, by rwa [cylWord]⟩, memWord _ _⟩

theorem exterior (h : AO U) : AO (fun r x => interior (U r x)ᶜ) := by
  refine ⟨fun _ _ => isOpen_interior, ?_⟩
  refine Ar.equiv (p := fun r (z : α × W) => ∀ v, z.2 <+: v →
    ¬JP491EffectiveSeparation.cyl v ⊆ U r z.1) ?_
    (fun r z => (cover_exterior _ (h.op r z.1) _).symm)
  apply Ar.all
  exact (Ar.pref (snd.comp fst) snd).imp (h.cov.sub ((fst.comp fst).pair snd)).neg

theorem ite {p : RealVar → α → Prop} [∀ r, DecidablePred (p r)]
    (hp : Ar p) (h : AO U) (g : AO V) : AO (fun r x => if p r x then U r x else V r x) := by
  refine ⟨fun r x => by split; exact h.op r x; exact g.op r x, ?_⟩
  exact (((hp.sub fst).conj h.cov).disj ((hp.neg.sub fst).conj g.cov)).equiv
    fun r z => by by_cases e : p r z.1 <;> simp [e]

end AO
end InvariantsUniversality.JPCube.Effective
