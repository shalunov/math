import IU13BTPath

/-! The failure in each direction has a ground finite certificate.
The empty set signals a failed stem comparison. Otherwise use the
indices of a commitment, a newly required term, and a disagreeing bit. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {a : Assignment} {e : Enum} {v : ℕ → Second} {T : Z} {k : ℕ} {s : Stem}

def cert (j n i : ℕ) := pair (digit j) (pair (digit n) (digit i))

def Evidence (s t : Stem) (x y : Vec k) (z : Z) :=
  (z = ∅ ∧ pair (idOf s) (idOf t) ∉ prefixes) ∨
    ∃ j : Fin k, ∃ n ≥ t.len, n < s.len ∧ ∃ i < n, z = cert j.val n i ∧
      bits (s.pad n (clip (limit s) (x j))) i ≠ clip s.len (y j) i

theorem evidence_mem (g : Ground) {t : Stem} {x y : Vec k} {z : Z}
    (h : Evidence s t x y z) : z ∈ g.M := by
  rcases h with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,rfl,_⟩
  · simpa [digit] using g.nat 0
  · have b := g.B.checkFragment g.P
    exact b.pair (g.nat _) (b.pair (g.nat _) (g.nat _))

theorem evidence_iff (s t : Stem) (x y : Vec k) :
    (∃ z, Evidence s t x y z) ↔ ¬ (More s t ∧ ∀ j, Fits s t (x j) (y j)) := by
  have p (j : Fin k) : Fits s t (clip (limit s) (x j)) (clip s.len (y j)) ↔
      Fits s t (x j) (y j) :=
    ⟨fits_same _ _ (clip_same _ _) (clip_same _ _),
      fits_same _ _ (fun i h => (clip_same _ _ i h).symm)
        (fun i h => (clip_same _ _ i h).symm)⟩
  constructor
  · rintro ⟨_,⟨_,h⟩ | ⟨j,n,r,l,i,q,_,u⟩⟩ ⟨m,a⟩
    · exact h ((prefixes_iff _ _).mpr m)
    · exact u ((p j).mpr (a j) n r l i q)
  · intro h
    by_cases m : More s t
    · have w : ¬ ∀ j, Fits s t (clip (limit s) (x j)) (clip s.len (y j)) :=
        fun a => h ⟨m,fun j => (p j).mp (a j)⟩
      unfold Fits at w
      push Not at w
      obtain ⟨j,n,r,l,i,q,u⟩ := w
      exact ⟨_,.inr ⟨j,n,r,l,i,q,rfl,u⟩⟩
    · exact ⟨_,.inl ⟨rfl,fun q => m ((prefixes_iff _ _).mp q)⟩⟩

def point (b : Second) : Vec (Fintype.card ↥b.H) :=
  fun i => ((Fintype.equivFin ↥b.H).symm i).val

theorem certificate_iff (g : Ground) (a : Assignment) (s : Stem) (b : Second)
    (x y : Vec k) :
    Reject a s b x y ↔
      ∃ p ∈ g.M, ∃ q ∈ g.M,
        Evidence s b.s (point b) (a.total ∘ point b) p ∧ Evidence b.s s x y q := by
  have h : (∀ z ∈ b.H, Fits s b.s z (a.total z)) ↔
      ∀ j, Fits s b.s (point b j) ((a.total ∘ point b) j) := by
    constructor
    · exact fun l j => l _ ((Fintype.equivFin ↥b.H).symm j).property
    · intro l z hz
      obtain ⟨j,w⟩ := (Fintype.equivFin ↥b.H).symm.surjective ⟨z,hz⟩
      have r : point b j = z := congrArg Subtype.val w
      simpa only [Function.comp_apply,r] using l j
  rw [Reject,h,not_or,← evidence_iff,← evidence_iff]
  exact ⟨fun ⟨⟨_,u⟩,_,v⟩ => ⟨_,evidence_mem g u,_,evidence_mem g v,u,v⟩,
    fun ⟨_,_,_,_,u,v⟩ => ⟨⟨_,u⟩,_,v⟩⟩

theorem level_certificates (g : Ground) {i : ℕ} {f : Frame k} (h : Good a e v s i f) :
    ∃ p ∈ g.M, ∃ q ∈ g.M,
      Evidence s (v i).s (point (v i)) (a.total ∘ point (v i)) p ∧
      Evidence (v i).s s f.x f.y q :=
  (certificate_iff g _ _ _ _ _).mp h.2.2.2.2

end IU13B.Search
