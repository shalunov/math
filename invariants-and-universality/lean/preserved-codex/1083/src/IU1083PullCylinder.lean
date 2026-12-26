import IU1083Tests

/-! Substitution into a cylinder requires only the individual coordinate
codes and the pullback of the constant empty event. This is the actual
raw tree of pullBit, including all redundant tail entries. -/
noncomputable section
namespace IU1083.FO.Cylinder
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text Streams
variable {n : ℕ} {M : Z} {a : ℕ → Code}

abbrev source (a : ℕ → Code) := graph fun i => (a i).raw
abbrev tail (a : ℕ → Code) := (Code.empty.pullBit a).raw
def part (a : ℕ → Code) (w : Word) (i : ℕ) := ((bit w i).pullBit a).raw

theorem tail_mem (b : Basic M) (h : Arithmetic M) (ha : source a ∈ M) : tail a ∈ M := by
  have z := natural b 0
  have u := b.pair z (graph_value b ha 0)
  have v := b.pair z u
  unfold tail Code.empty Code.meet
  rw [Code.pullBit,Code.raw,Code.pullBit,Code.raw]
  apply b.pair z
  apply b.pair (natural b 1)
  simpa only [apply_ite (Code.pullBit a),apply_ite Code.raw,Code.pullBit,Code.raw] using
    h.step _ u _ v

def Sub (M A d w i v : Z) := ∃ l ∈ M, Length w l ∧
  ((i ∈ l ∧ ∃ x ∈ M, pair i x ∈ A ∧
    ((Digit w i ∧ v = pair (nat 0) x) ∨ (¬ Digit w i ∧ v = x))) ∨
    (i ∉ l ∧ v = d))

theorem sub_def (A d w i v : Fin n) :
    Represented (fun M e => Sub M (e A) (e d) (e w) (e i) (e v)) := by
  unfold Sub
  apply Represented.some
  apply both
  · apply length_def
  apply either
  · apply both
    · apply member
    apply Represented.some
    apply both
    · apply pairMem
    apply either
    · apply both
      · apply digit_def
      · apply Boundary.flag_def false
    apply both
    · apply no
      apply digit_def
    · apply equal
  apply both
  · apply no
    apply member
  · apply equal

theorem part_defines (b : Basic M) (h : Arithmetic M) (ha : source a ∈ M) (w : Word) :
    Defines M (part a w) (Sub M (source a) (tail a) (tag w)) := by
  intro i
  have hi : (a i).raw ∈ M := graph_value b ha i
  constructor
  · unfold part bit
    split
    · split
      · exact b.pair (natural b 0) hi
      · exact hi
    · exact tail_mem b h ha
  · intro v _
    have hm := natural b w.length
    simp only [Sub,length_tag,source,mem_graph]
    by_cases k : i < w.length
    · cases e : w[i] <;>
        simp [hm,nat_lt,k,digit_iff w k,e,hi,part,bit,Code.pullBit,Code.raw,eq_comm]
    · simp [hm,nat_lt,k,part,bit,tail,eq_comm]

theorem parts : ∀ᶠ M in finiteZFC, ∀ a, source a ∈ M → ∀ w, graph (part a w) ∈ M := by
  filter_upwards [basic,arithmetic,make (sub_def (n := 5) 4 3 2 1 0)] with M b h k a ha w
  exact k _ (((nilIn.push ha).push (tail_mem b h ha)).push (tag_in b w)) _
    (part_defines b h ha w)

theorem pull_mem : ∀ᶠ M in finiteZFC, ∀ a, source a ∈ M →
    ∀ w, ((cylinderCode w).pullBit a).raw ∈ M := by
  filter_upwards [basic,parts] with M b k a ha w
  exact b.pair (natural b 0) (b.pair (natural b 1) (k a ha w))

def Pulled (M A d w y : Z) := ∃ f ∈ M, Line M (Sub M A d w) f ∧
  ∃ v ∈ M, v = pair (nat 1) f ∧ y = pair (nat 0) v

theorem pulled_def (A d w y : Fin n) :
    Represented (fun M e => Pulled M (e A) (e d) (e w) (e y)) := by
  unfold Pulled Line
  apply Represented.some
  apply both
  · apply every
    apply equiv
    · apply member
    apply Represented.some
    apply both
    · apply number_def
    apply Represented.some
    apply both
    · apply sub_def
    · apply pairEq
  apply Represented.some
  apply both
  · apply Boundary.flag_def true
  · apply Boundary.flag_def false

theorem pulled_iff (b : Basic M) (h : Arithmetic M) (ha : source a ∈ M)
    (w : Word) (hp : graph (part a w) ∈ M) (y : Z) :
    Pulled M (source a) (tail a) (tag w) y ↔ ((cylinderCode w).pullBit a).raw = y := by
  constructor
  · rintro ⟨f,hf,l,_,_,rfl,rfl⟩
    rw [← (line_iff b hp (part_defines b h ha w) hf).mp l]
    rfl
  · rintro rfl
    exact ⟨_,hp,(line_iff b hp (part_defines b h ha w) hp).mpr rfl,
      _,b.pair (natural b 1) hp,rfl,rfl⟩

end IU1083.FO.Cylinder
