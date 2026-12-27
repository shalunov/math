import IU13BCarrier

/-! Two further pure tables. One compares stems, the other records
finite input and output cylinders. Neither uses any assignment,
commitment, order on triples, generic, or ground. -/
noncomputable section
namespace IU13B.Tables
open scoped Classical
open IUActualGroundForcing IU13B.First.Ground IU13B.Internal ZFSet

def More (s t : Stem) :=
  t.len ≤ s.len ∧ ∀ n < t.len, s.pad n = t.pad n

def prefixes : Z := range fun z : {p : Stem × Stem // More p.1 p.2} =>
  pair (idOf z.val.1) (idOf z.val.2)

theorem id_inj : Function.Injective idOf := digit_inj.comp number.injective

theorem prefixes_iff (s t : Stem) : pair (idOf s) (idOf t) ∈ prefixes ↔ More s t := by
  constructor
  · intro h
    obtain ⟨z,k⟩ := mem_range.mp h
    obtain ⟨rfl,rfl⟩ := And.intro (id_inj (pair_inj.mp k).1) (id_inj (pair_inj.mp k).2)
    exact z.property
  · exact fun h => mem_range.mpr ⟨⟨(s,t),h⟩,rfl⟩

def limit (s : Stem) := (Finset.range s.len).sup (fun n => depth (s.pad n))

def Fits (s t : Stem) (x y : C) :=
  ∀ n ≥ t.len, n < s.len → ∀ i < n, bits (s.pad n x) i = y i

theorem fits_same (s t : Stem) {x y x' y' : C} (hx : Same (limit s) x x')
    (hy : Same s.len y y') (h : Fits s t x y) : Fits s t x' y' := by
  intro n l u i hi
  have b : depth (s.pad n) ≤ limit s :=
    Finset.le_sup (f := fun n => depth (s.pad n)) (Finset.mem_range.mpr u)
  have a : UniformAt (s.pad n) (depth (s.pad n)) := Nat.find_spec (uniform (s.pad n))
  rw [← a x x' (fun j hj => hx j (hj.trans_le b)),h n l u i hi,hy i (hi.trans u)]

def entry (s t : Stem) (x y : C) : Z :=
  pair (pair (idOf s) (idOf t))
    (pair (pair (width (limit s)) (tape x)) (pair (width s.len) (tape y)))

def grid : Z := range fun z : {p : (Stem × Stem) × ℕ × ℕ //
    p.2.1 < 2 ^ limit p.1.1 ∧ p.2.2 < 2 ^ p.1.1.len ∧
    Fits p.1.1 p.1.2 (sample p.2.1) (sample p.2.2)} =>
  entry z.val.1.1 z.val.1.2 (sample z.val.2.1) (sample z.val.2.2)

def Match (m a x : Z) := ∀ i ∈ m, i ∈ a ↔ i ∈ x

def Yes (M T s t x y : Z) :=
  ∃ m ∈ M, ∃ a ∈ M, ∃ n ∈ M, ∃ b ∈ M,
    pair (pair s t) (pair (pair m a) (pair n b)) ∈ T ∧ Match m a x ∧ Match n b y

theorem match_iff (d : ℕ) (u v : C) :
    Match (width d) (tape u) (tape v) ↔ Same d u v := by
  constructor
  · intro h i hi
    have k := h _ ((width_iff i d).mpr hi)
    rw [mem_tape,mem_tape] at k
    exact Bool.eq_iff_iff.mpr k
  · intro h j hj
    obtain ⟨i,rfl⟩ := mem_range.mp hj
    rw [mem_tape,mem_tape,h i.val i.isLt]

variable {M : Z}

theorem grid_iff (P : InternalForcing M) (hg : grid ∈ M) (s t : Stem) (x y : C) :
    Yes M grid (idOf s) (idOf t) (tape x) (tape y) ↔ Fits s t x y := by
  constructor
  · rintro ⟨m,_,a,_,n,_,b,_,h,k,l⟩
    obtain ⟨z,u⟩ := mem_range.mp h
    obtain ⟨u,v⟩ := pair_inj.mp u
    obtain ⟨rfl,rfl⟩ := And.intro (id_inj (pair_inj.mp u).1) (id_inj (pair_inj.mp u).2)
    obtain ⟨p,q⟩ := pair_inj.mp v
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact fits_same _ _ ((match_iff _ _ _).mp k) ((match_iff _ _ _).mp l) z.property.2.2
  · intro h
    let i := pack (limit s) x
    let j := pack s.len y
    have hx := trunc (limit s) x
    have hy := trunc s.len y
    have f : Fits s t (sample i.val) (sample j.val) :=
      fits_same s t (fun a b => (hx a b).symm) (fun a b => (hy a b).symm) h
    have hg' : entry s t (sample i.val) (sample j.val) ∈ grid :=
      mem_range.mpr ⟨⟨((s,t),i.val,j.val),i.isLt,j.isLt,f⟩,rfl⟩
    obtain ⟨u,v⟩ := parts P (parts P (P.down hg hg')).2
    exact ⟨_,(parts P u).1,_,(parts P u).2,_,(parts P v).1,_,(parts P v).2,
      hg',(match_iff _ _ _).mpr hx,(match_iff _ _ _).mpr hy⟩

end IU13B.Tables
