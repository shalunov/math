import IU1083Arithmetic

/-! Actual cylinder code formation using the finite-word digit test,
including the infinite constant tail of the retained code. -/
noncomputable section
namespace IU1083.FO.Cylinder
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text Streams
variable {n : ℕ} {M : Z}

def bit (w : Word) (i : ℕ) : Code :=
  if h : i < w.length then (if w[i] then .neg (.bit i) else .bit i) else Code.empty

def At (M d z w i v : Z) := ∃ l ∈ M, Length w l ∧
  ((i ∈ l ∧ ((Digit w i ∧ v = pair z i) ∨ (¬ Digit w i ∧ v = i))) ∨
    (i ∉ l ∧ v = d))

theorem at_def (d z w i v : Fin n) :
    Represented (fun M e => At M (e d) (e z) (e w) (e i) (e v)) := by
  unfold At
  apply Represented.some
  apply both
  · apply length_def
  apply either
  · apply both
    · apply member
    apply either
    · apply both
      · apply digit_def
      · apply pairEq
    apply both
    · apply no
      apply digit_def
    · apply equal
  apply both
  · apply no
    apply member
  · apply equal

theorem empty_mem (b : Basic M) (a : Arithmetic M) : Code.empty.raw ∈ M := by
  have h := natural b 0
  have u : (Code.bit 0).neg.raw ∈ M := b.pair h h
  have v : (Code.bit 0).neg.neg.raw ∈ M := b.pair h u
  apply b.pair h
  apply b.pair (natural b 1)
  simpa only [apply_ite Code.raw] using a.step _ u _ v

theorem bit_defines (b : Basic M) (a : Arithmetic M) (w : Word) :
    Defines M (fun i => (bit w i).raw) (At M Code.empty.raw (nat 0) (tag w)) := by
  intro i
  constructor
  · dsimp only [bit]
    split
    · split
      · exact b.pair (natural b 0) (natural b i)
      · exact natural b i
    · exact empty_mem b a
  · intro v _
    simp only [At,length_tag]
    have hm := natural b w.length
    by_cases h : i < w.length
    · cases k : w[i] <;> simp [hm,nat_lt,h,digit_iff w h,k,bit,Code.raw,eq_comm]
    · simp [hm,nat_lt,h,bit,eq_comm]

theorem rows : ∀ᶠ M in finiteZFC, ∀ w, graph (fun i => (bit w i).raw) ∈ M := by
  filter_upwards [basic,arithmetic,make (at_def (n := 5) 2 3 4 1 0)] with M b a k w
  exact k _ (((nilIn.push (tag_in b w)).push (natural b 0)).push (empty_mem b a)) _
    (bit_defines b a w)

theorem cylinder : ∀ᶠ M in finiteZFC, ∀ w, (cylinderCode w).raw ∈ M := by
  filter_upwards [basic,rows] with M b h w
  exact b.pair (natural b 0) (b.pair (natural b 1) (h w))

def Encodes (M d z o w y : Z) := ∃ f ∈ M, Line M (At M d z w) f ∧
  ∃ v ∈ M, v = pair o f ∧ y = pair z v

theorem encodes_def (d z o w y : Fin n) :
    Represented (fun M e => Encodes M (e d) (e z) (e o) (e w) (e y)) := by
  unfold Encodes Line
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
    · apply at_def
    · apply pairEq
  apply Represented.some
  apply both <;> apply pairEq

theorem encodes_iff (b : Basic M) (a : Arithmetic M)
    (r : ∀ w, graph (fun i => (bit w i).raw) ∈ M) (w : Word) (y : Z) :
    Encodes M Code.empty.raw (nat 0) (nat 1) (tag w) y ↔ (cylinderCode w).raw = y := by
  constructor
  · rintro ⟨f,hf,l,_,_,rfl,rfl⟩
    rw [← (line_iff b (r w) (bit_defines b a w) hf).mp l]
    rfl
  · rintro rfl
    exact ⟨_,r w,(line_iff b (r w) (bit_defines b a w) (r w)).mpr rfl,
      _,b.pair (natural b 1) (r w),rfl,rfl⟩

theorem convert_matrix : ∀ᶠ M in finiteZFC, ∀ w, IU1083.matrix w ∈ M →
    graph (fun n => graph fun i => (cylinderCode (w n i)).raw) ∈ M := by
  have h : Represented (fun M (e : Env 7) =>
      ∃ f ∈ M, pair (e 2) f ∈ e 3 ∧ ∃ t ∈ M, pair (e 1) t ∈ f ∧
        Encodes M (e 4) (e 5) (e 6) t (e 0)) := by
    apply Represented.some
    apply both
    · apply pairMem
    apply Represented.some
    apply both
    · apply pairMem
    · apply encodes_def
  filter_upwards [basic,arithmetic,rows,cylinder,matrix_of h] with M b a r c k w hw
  apply k _ ((((nilIn.push (natural b 1)).push (natural b 0)).push (empty_mem b a)).push hw)
  intro i j
  refine ⟨c _,fun y _ => ?_⟩
  have hf := graph_value b (s := fun i => graph fun j => tag (w i j)) hw i
  change (∃ f ∈ M, pair (nat i) f ∈ IU1083.matrix w ∧ ∃ t ∈ M, pair (nat j) t ∈ f ∧
    Encodes M Code.empty.raw (nat 0) (nat 1) t y) ↔ (cylinderCode (w i j)).raw = y
  simp only [IU1083.matrix,mem_graph]
  constructor
  · rintro ⟨_,_,rfl,_,_,k,t⟩
    obtain rfl := (mem_graph _ _ _).mp k
    exact (encodes_iff b a r _ _).mp t
  · intro p
    exact ⟨_,hf,rfl,_,tag_in b _,(mem_graph _ _ _).mpr rfl,(encodes_iff b a r _ _).mpr p⟩

theorem row_image : ∀ᶠ M in finiteZFC, ∀ w, IU1083.matrix w ∈ M → ∀ n, row (w n) ∈ M := by
  filter_upwards [basic,Streams.image] with M b k w hw n
  exact k _ (graph_value b (s := fun n => graph fun i => tag (w n i)) hw n)

end IU1083.FO.Cylinder
