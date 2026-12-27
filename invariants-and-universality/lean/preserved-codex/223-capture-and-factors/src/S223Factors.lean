import S223Essential
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

def Minimal (M : Model.{u}) (I a Y F : M.obj) :=
  Factor M I a Y F ∧ ∀ K, M.sub K F → Factor M I a Y K → K = F

theorem minimal_unique (ad : AD M) (c : CountableIn M I)
    (u : Minimal M I a Y F) (v : Minimal M I a Y G) : F = G :=
  M.ext _ _ fun i => (factor_essential ad c u.1 u.2 i).trans
    (factor_essential ad c v.1 v.2 i).symm

def Factors (M : Model.{u}) (I J a H S₀ : M.obj) :=
  ArrayOf M J (read M S₀) S₀ ∧ ∀ j, M.mem j J → Minimal M I a (read M H j) (read M S₀ j)

theorem min_graph (ad : AD M) (c : CountableIn M I) (a : M.obj)
    (f : Family M I J H) : ∃ S₀, Factors M I J a H S₀ := by
  let P := fun j F => Minimal M I a (read M H j) F
  let g := fun j => pick M.empty (P j)
  have d : V (base M) g := by
    apply V.pick (r:=P) (V.const _)
    unfold P Minimal Factor OneOutput DegreesAt ArrayOf Output Sets.sub
    cp223
  refine ⟨_,canonical d,fun j hj => ?_⟩
  obtain ⟨F,t⟩ := minimal_factor ad c (f _ hj) a
  rw [array_read (array_spec d) hj]
  unfold g
  rw [pick_spec (p:=P j) t (fun _ h => minimal_unique ad c h t)]
  exact t

theorem contains_computed (ad : AD M) (c : CountableIn M I)
    (s : Factor M I a Y F) :
    Typical M I (fun r => ∀ i, M.mem i I → Cone M (X M a r i) (Output M I a Y r) → M.mem i F) := by
  obtain ⟨h,G,g,p⟩ := s
  apply (typical_pair p (off_mask ad c h.1 g a)).imp
  rintro r _ ⟨e,v⟩ i hi d
  rw [e] at d
  exact byContradiction (fun u => v i hi u d)

def ComputedInside (M : Model.{u}) (I J a H S₀ : M.obj) :=
  Typical M I (fun r => ∀ j, M.mem j J → ∀ i, M.mem i I →
    Cone M (X M a r i) (Output M I a (read M H j) r) → M.mem i (read M S₀ j))

/-- Unconditional least degree factors with exact resampling masks,
simultaneously containing every computed input. No inverse containment
or common-lower claim is built into this conclusion. -/
theorem least_factors (ad : AD M) (c : CountableIn M I)
    (q : CountableIn M J) (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Factors M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ ComputedInside M I J a H S₀ := by
  obtain ⟨S₀,s⟩ := min_graph ad c a f
  have e (j) (hj : M.mem j J) := factor_essential ad c (s.2 _ hj).1 (s.2 _ hj).2
  refine ⟨S₀,s,fun j hj i _ => e j hj i,?_,?_⟩
  · intro j hj R G v t i hi
    exact factor_contains v t ((e j hj i).mp hi)
  apply simultaneous_of_ad ad c q
  · unfold Output X row; cp223
  exact fun _ hj => contains_computed ad c (s.2 _ hj).1

theorem agree_reader (ad : AD M) (c : CountableIn M I) (f : OneOutput M I Y)
    (s : Minimal M I a Y F) (r : Reads M I G a Y) : F = G :=
  M.ext _ _ fun i => (factor_essential ad c s.1 s.2 i).trans
    (exact_resampling ad c f r i).symm

/-- Preserve the same nominal family of least masks in both branches. -/
theorem least_factors_and_alternative (ad : AD M) (c : CountableIn M I)
    (q : CountableIn M J) (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Factors M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ ComputedInside M I J a H S₀ ∧
      ((Supports M I J a H S₀ ∧ Path.Conclusion M I J a H S₀) ∨ ObstructedOne M) := by
  obtain ⟨S₀,s,e,t,v⟩ := least_factors ad c q a f
  refine ⟨S₀,s,e,t,v,or_iff_not_imp_right.mpr ?_⟩
  intro no
  have r : Supports M I J a H S₀ := by
    refine ⟨s.1,fun j hj => ?_⟩
    obtain ⟨G,r⟩ := (reader_or_one ad c (f j hj) a).resolve_right no
    rw [agree_reader ad c (f j hj) (s.2 _ hj) r]
    exact r
  exact ⟨r,from_readers ad c q f r⟩

end IU223FO.Slice
