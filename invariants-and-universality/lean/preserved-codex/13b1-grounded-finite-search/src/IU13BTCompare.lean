import IU13BTAssignment

/-! The two directions of the original clopen compatibility test.
A row needs only the input depth of the enumerated stem and the
corresponding number of output bits. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {k : ℕ}

def Enough (t : Stem) (d : ℕ) := limit t ≤ d ∧ t.len ≤ d

def Reject (a : Assignment) (s : Stem) (b : Second) (x y : Vec k) :=
  ¬ ((More s b.s ∧ ∀ z ∈ b.H, Fits s b.s z (a.total z)) ∨
     (More b.s s ∧ ∀ j, Fits b.s s (x j) (y j)))

def candidate (s : Stem) (x : Vec k) : Second := ⟨s,Finset.univ.image x⟩

theorem candidate_iff (s : Stem) (x : Vec k) (z : C) :
    z ∈ (candidate s x).H ↔ ∃ j, x j = z := by
  simp [candidate]

theorem fits_iff (L : C → C) (b c : Second) :
    Second.Fits L b c ↔ More b.s c.s ∧ ∀ z ∈ c.H, Fits b.s c.s z (L z) := by
  constructor
  · rintro ⟨l,_,w,f⟩
    exact ⟨⟨l,w⟩,fun z h n j p => f n j p z h⟩
  · rintro ⟨⟨l,w⟩,f⟩
    exact ⟨l,fun _ h => h,w,fun n j p z h => f z h n j p⟩

theorem reject_iff {L : C → C} {a : Assignment} (r : Respects L a)
    {b : Second} (h : Dom a b) (s : Stem) {x y : Vec k} (l : ∀ j, L (x j) = y j) :
    Reject a s b x y ↔ ¬ Second.Compatible L (candidate s x) b := by
  rw [Second.compatible_iff,fits_iff,fits_iff,Reject]
  apply not_congr
  apply or_congr
  · apply and_congr_right
    intro _
    exact forall_congr' fun z => imp_congr_ctx Iff.rfl fun hz => by
      rw [respects_change r (b := b) h z hz]; rfl
  · apply and_congr_right
    intro _
    constructor
    · intro w z hz
      obtain ⟨j,rfl⟩ := (candidate_iff s x z).mp hz
      rw [l]
      exact w j
    · intro w j
      rw [← l j]
      exact w _ ((candidate_iff s x _).mpr ⟨j,rfl⟩)

def Reads (f : Frame k) (x y : Vec k) :=
  ∀ j, Same f.d (f.x j) (x j) ∧ Same f.d (f.y j) (y j)

theorem reads_approx (x y : Vec k) (d : ℕ) : Reads (approx d x y) x y :=
  fun _ => ⟨clip_same _ _,clip_same _ _⟩

theorem finite_reject {f : Frame k} {x y : Vec k} (l : Reads f x y)
    (a : Assignment) (s : Stem) (b : Second) (e : Enough b.s f.d) :
    Reject a s b f.x f.y ↔ Reject a s b x y := by
  unfold Reject
  apply not_congr
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall_congr'
  intro j
  have u : Same (limit b.s) (f.x j) (x j) := fun i hi => (l j).1 i (hi.trans_le e.1)
  have v : Same b.s.len (f.y j) (y j) := fun i hi => (l j).2 i (hi.trans_le e.2)
  exact ⟨fits_same _ _ u v,fits_same _ _ (fun _ h => (u _ h).symm)
    (fun _ h => (v _ h).symm)⟩

def Good (a : Assignment) (e : Enum) (v : ℕ → Second) (s : Stem) (i : ℕ) (f : Frame k) :=
  i < f.d ∧ Function.Injective f.x ∧ Check e i f ∧ Enough (v i).s f.d ∧
    Reject a s (v i) f.x f.y

def Test (M A k s d R j h w : Z) :=
  Sub w d ∧ (∃ t ∈ M, pair j t ∈ machine Numeric.span ∧ Sub t d) ∧
    ¬ ((pair s j ∈ prefixes ∧ ∀ z ∈ h, ∃ y ∈ M, pair z y ∈ A ∧ Yes M grid s j z y) ∨
       (pair j s ∈ prefixes ∧ Each M k R (fun _ x y => Yes M grid j s x y)))

theorem sub_digits (d e : ℕ) : Sub (digit d) (digit e) ↔ d ≤ e := by
  constructor
  · intro l
    by_contra! k
    exact (Nat.lt_irrefl e) (inside.mp (l _ (inside.mpr k)))
  · intro h z hz
    obtain ⟨i,k,rfl⟩ := (digit_mem _ _).mp hz
    exact inside.mpr (k.trans_le h)

theorem test_iff (g : Ground) (hg : grid ∈ g.M)
    {a : Assignment} (ma : graph a ∈ g.M)
    {b : Second} (h : Dom a b) (s : Stem) {f : Frame k} (m : rows f.x f.y ∈ g.M) :
    Test g.M (graph a) (digit k) (idOf s) (digit f.d) (rows f.x f.y)
        (idOf b.s) (holds b.H) (width b.s.len) ↔
      Enough b.s f.d ∧ Reject a s b f.x f.y := by
  have depth : (∃ t ∈ g.M, pair (idOf b.s) t ∈ machine Numeric.span ∧ Sub t (digit f.d)) ↔
      limit b.s ≤ f.d := by
    constructor
    · rintro ⟨t,_,l,w⟩
      obtain ⟨n,r⟩ := mem_range.mp l
      obtain ⟨e,rfl⟩ := pair_inj.mp r
      rw [digit_inj e,Numeric.span_number,sub_digits] at w
      exact w
    · intro l
      exact ⟨_,g.nat (limit b.s),(machine_iff _ _ _).mpr (Numeric.span_number _),
        (sub_digits _ _).mpr l⟩
  have old : (∀ z ∈ holds b.H, ∃ y ∈ g.M,
      pair z y ∈ graph a ∧ Yes g.M grid (idOf s) (idOf b.s) z y) ↔
      ∀ z ∈ b.H, Fits s b.s z (a.total z) := by
    constructor
    · intro l z hz
      obtain ⟨y,_,p,q⟩ := l _ ((holds_iff _ _).mpr hz)
      obtain ⟨r,j⟩ := mem_range.mp p
      obtain ⟨e,rfl⟩ := pair_inj.mp j
      have t : a.val z = some r.val.2 := tape_inj e ▸ r.property
      rw [Assignment.total_eq t]
      exact (grid_iff g.P hg _ _ _ _).mp q
    · intro l z hz
      obtain ⟨x,rfl⟩ := mem_range.mp hz
      have p := mem_graph.mpr ((⟨a,b,h⟩ : R).data x.property)
      exact ⟨_,(parts g.P (g.P.down ma p)).2,p,(grid_iff g.P hg _ _ _ _).mpr (l _ x.property)⟩
  rw [Test,width_eq,sub_digits,depth,old,each_iff g.P m,prefixes_iff,prefixes_iff]
  simp only [grid_iff g.P hg]
  exact ⟨fun ⟨l,r,j⟩ => ⟨⟨r,l⟩,j⟩,fun ⟨⟨r,l⟩,j⟩ => ⟨l,r,j⟩⟩

end IU13B.Search
