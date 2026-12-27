import P223Necessary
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

/-- Index the analytic residue by the failed original site. -/
def Residual (M : Model.{u}) (I a Y i : M.obj) :=
  M.mem i I ∧ Positive M (extended M I) (changed M I a Y i) ∧ ¬Hit M I a Y i ∧
    Typical M (erase M I i) (fun r => AE M (fun u =>
      let R := inserted M I a Y i r
      let b := join (row M a i) u
      isMap M R ∧ DiffuseLaw R b ∧ ¬charged R b (degree b) ∧ Anchored R b))

theorem residual (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (hi : M.mem i I) (h : Positive M (extended M I) (changed M I a Y i)) (n : ¬Hit M I a Y i) :
    Residual M I a Y i := by
  refine ⟨hi,h,n,?_⟩
  apply (site_failure ad c y hi h n).imp
  intro r _ t
  apply t.imp
  intro u z
  have f := insert_isMap y a i r
  exact ⟨f,z.1,z.2,anchor ad f z.1 z.2⟩

theorem residual_one (c : CountableIn M I) (p : Residual M I a Y i) : ObstructedOne M := by
  obtain ⟨_,_,u⟩ := witness (tail_count c (single M i)) p.2.2.2
  obtain ⟨_,_,_,_,G,C,E,o,_⟩ := u.choose
  exact ⟨_,G,C,E,o⟩

theorem gap_at (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (s : Minimal M I a Y F) (hi : M.mem i F) (n : ¬Hit M I a Y i) :
    Residual M I a Y i :=
  residual ad c y (s.1.1.1 i hi) ((factor_essential ad c s.1 s.2 i).mp hi) n

theorem gap_common (ad : AD M) (c : CountableIn M I) (f : Family M I J H)
    (s : Factors M I J a H S₀) (k : Computed M I J a H S₀ K)
    (z : Domain M I J a H S₀ K r) (sub : M.sub U J) (ne : ∃ j, M.mem j U)
    (h : ∀ j, M.mem j U → M.mem i (read M S₀ j)) (v : ¬Common M I a H U r) :
    ∃ j, M.mem j U ∧ Residual M I a (read M H j) i := by
  apply byContradiction
  intro no
  apply v ((bounds z sub ne).1 ⟨i,?_⟩)
  intro j hj
  have l := s.2 _ (sub j hj)
  refine ((k.2 _ (sub j hj)).2.2 _).mpr ⟨l.1.1.1 _ (h j hj),?_⟩
  exact byContradiction fun n => no ⟨j,hj,gap_at ad c (f _ (sub j hj)) l (h j hj) n⟩

theorem gap_pair (ad : AD M) (c : CountableIn M I) (f : Family M I J H)
    (s : Factors M I J a H S₀) (k0 : Computed M I J a H S₀ K)
    (v : Typical M I (Domain M I J a H S₀ K)) (hj : M.mem j J) (hk : M.mem k J)
    (p : PairLaw M I a (read M H j) (read M H k))
    (u : M.mem i (read M S₀ j)) (w : M.mem i (read M S₀ k)) :
    Residual M I a (read M H j) i ∨ Residual M I a (read M H k) i := by
  apply or_iff_not_imp_left.mpr
  intro n
  have b := independent_disjoint_hits ad c f v hj hk p
  have l := s.2 _ hj
  have t := s.2 _ hk
  apply gap_at ad c (f _ hk) t w
  intro e
  exact b i (((k0.2 _ hj).2.2 _).mpr ⟨l.1.1.1 _ u,
    byContradiction fun r => n (gap_at ad c (f j hj) l u r)⟩)
    (((k0.2 _ hk).2.2 _).mpr ⟨t.1.1.1 _ w,e⟩)

theorem read_or_residual (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Factors M I J a H S₀)
    (k0 : Computed M I J a H S₀ K) (v : Typical M I (Domain M I J a H S₀ K)) :
    (K = S₀ ∧ Supports M I J a H S₀ ∧ IU223FO.Path.Conclusion M I J a H S₀) ∨
    ∃ j i, M.mem j J ∧ M.mem i (read M S₀ j) ∧ Residual M I a (read M H j) i := by
  apply or_iff_not_imp_right.mpr
  intro n
  have l : K = S₀ := by
    apply array_eq k0.1 s.1
    intro j hj
    have u := k0.2 j hj
    have t := s.2 j hj
    apply M.ext
    intro i
    refine ⟨u.2.1 _,fun hi => (u.2.2 i).mpr ⟨t.1.1.1 _ hi,?_⟩⟩
    exact byContradiction fun b => n ⟨j,i,hj,hi,gap_at ad c (f _ hj) t hi b⟩
  subst K
  have h : Supports M I J a H S₀ := by
    refine ⟨s.1,fun j hj => ?_⟩
    obtain ⟨b,G,g,u⟩ := (s.2 _ hj).1
    obtain ⟨B,_,e⟩ := singleton_map g
    refine ⟨b,B,(typical_pair v u).imp ?_⟩
    rintro r _ ⟨z,p⟩
    exact ⟨z.2.2.1 j hj,fun _ => by rw [e,p]⟩
  exact ⟨rfl,h,IU223FO.Slice.from_readers ad c q f h⟩

end IU223FO.Project
