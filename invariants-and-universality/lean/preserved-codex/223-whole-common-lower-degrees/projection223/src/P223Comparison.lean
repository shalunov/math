import P223Samples
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

/-- Equality of actual laws preserves the whole observable intersection test,
even if a support reader for one side has yet to be obtained. -/
theorem compare_laws {I' b H' T K' : M.obj} (c' : CountableIn M I')
    (f : Family M I J H) (g : Family M I' J H')
    (v : Typical M I (Domain M I J a H S₀ K))
    (w : Typical M I' (Domain M I' J b H' T K'))
    (e : law M I J a H = law M I' J b H')
    (sub : M.sub U J) (ne : ∃ j, M.mem j U) :
    Overlap M K U → Overlap M T U := by
  intro h
  have q := (common_tests f g e sub).mp (v.imp fun _ _ p => (bounds p sub ne).1 h)
  obtain ⟨_,_,l,k⟩ := witness c' (typical_pair w q)
  exact (bounds l sub ne).2 k

theorem compare_singletons {I' b H' T K' : M.obj} (c : CountableIn M I) (c' : CountableIn M I')
    (f : Family M I J H) (g : Family M I' J H')
    (v : Typical M I (Domain M I J a H S₀ K))
    (w : Typical M I' (Domain M I' J b H' T K'))
    (e : law M I J a H = law M I' J b H') (hj : M.mem j J) :
    Overlap M S₀ (single M j) ↔ Overlap M T (single M j) := by
  have s : M.sub (single M j) J := fun _ h => (single_mem.mp h).symm ▸ hj
  have u := common_tests f g e s
  constructor
  · intro h
    obtain ⟨_,_,z,k⟩ := witness c' (typical_pair w
      (u.mp (v.imp fun _ _ p => (singleton_iff f p hj).mp h)))
    exact (singleton_iff g z hj).mpr k
  intro h
  obtain ⟨_,_,z,k⟩ := witness c (typical_pair v
    (u.mpr (w.imp fun _ _ p => (singleton_iff g p hj).mp h)))
  exact (singleton_iff f z hj).mpr k

/-- The common witness outside the constants contradicts genuine independent
sampling. A common witness misses both constants by the least-head theorem. -/
theorem independent_no_common (ad : AD M) (c : CountableIn M I)
    (f : Family M I J H) (v : Typical M I (Domain M I J a H S₀ K))
    (hj : M.mem j J) (hk : M.mem k J)
    (p : PairLaw M I a (read M H j) (read M H k)) :
    Typical M I (fun r => ¬Common M I a H (M.pair j k) r) := by
  have s : M.sub (M.pair j k) J := by
    intro i hi
    rcases (M.pair_spec _ _ _).mp hi with rfl|rfl
    · exact hj
    exact hk
  have l : M.mem j (M.pair j k) := (M.pair_spec _ _ _).mpr (.inl rfl)
  have t : M.mem k (M.pair j k) := (M.pair_spec _ _ _).mpr (.inr rfl)
  apply (typical_pair v (pair_avoids ad c (f _ hj) (f _ hk) p)).imp
  rintro r _ ⟨d,h⟩ ⟨_,⟨x,rfl⟩,b,n⟩
  obtain ⟨_,_,_,e⟩ := common_head d.2.1 s ⟨_,l⟩ b n
  exact (e k t).2 ((C_degree x).mpr
    (h x ((lower_degree _ _).mp (b _ l)) ((lower_degree _ _).mp (b _ t))))

theorem independent_disjoint_hits (ad : AD M) (c : CountableIn M I)
    (f : Family M I J H) (v : Typical M I (Domain M I J a H S₀ K))
    (hj : M.mem j J) (hk : M.mem k J)
    (p : PairLaw M I a (read M H j) (read M H k)) :
    Disjoint M (read M K j) (read M K k) := by
  obtain ⟨r,_,d,h⟩ := witness c (typical_pair v (pair_avoids ad c (f _ hj) (f _ hk) p))
  intro i a₁ a₂
  have b := (d.2.2.1 j hj i).mp a₁
  exact (d.1 _ hk).2.1 i b.1 (h _ b.2 ((d.2.2.1 k hk i).mp a₂).2)

theorem apart_pairwise (ad : AD M) (s : Factors M I J a H S₀)
    (u : Apart M J S₀) : Pairwise M I J a H :=
  fun j k hj hk n => disjoint_independent ad (s.2 j hj).1 (s.2 k hk).1 (u j k hj hk n)

theorem pairwise_apart_hits (ad : AD M) (c : CountableIn M I)
    (f : Family M I J H) (v : Typical M I (Domain M I J a H S₀ K))
    (p : Pairwise M I J a H) : Apart M J K :=
  fun j k hj hk n => independent_disjoint_hits ad c f v hj hk (p j k hj hk n)

end IU223FO.Project
