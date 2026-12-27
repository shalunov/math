import F223Rigidity
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding

variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}
open IU223FO.Project

/-- The same frozen complement supports the adverse conclusion at
the original base and at almost every translated base. -/
theorem anchored_fibers (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (u : AtSite M I a Y i) :
    Typical M (erase M I i) (fun r =>
      let Z := inserted M I a Y i r
      let x := row M a i
      isMap M Z ∧ DiffuseLaw Z x ∧ wide Z x ∧ ¬light Z x ∧
      AE M (fun t => wide Z (join x t) ∧ ¬light Z (join x t) ∧ Breakdown Z (join x t))) := by
  have b := typical_pair (diffuse_site ad c u.1 u.2.1) (absent_site ad c u.1 u.2.2.1)
  apply (typical_pair b (no_light_at_site ad u)).imp
  rintro r _ ⟨⟨d,v⟩,t⟩
  have f := insert_isMap y a i r
  have w := (input_dichotomy ad f d).resolve_left (fun h => by
    obtain ⟨_,e,k⟩ := (v.both h).choose
    exact e k)
  exact ⟨f,d,w,wide_disjoint w,t⟩

/-- Complete printed clauses or a concrete failed site in the very
family in question. The failure alternative is not eliminated. -/
theorem common_lower_or_wide (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (a : M.obj) (f : IU223FO.Family M I J H) :
    ∃ S₀, Factors M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Least M I J a H S₀ ∧
      ((Supports M I J a H S₀ ∧ Pattern M I J a H S₀ ∧ Intrinsic M I J a H S₀ ∧
        Pairs M I J a H S₀ ∧ (Pairwise M I J a H ↔ Apart M J S₀) ∧
        (Pairwise M I J a H → Samples M I J a H) ∧ IU223FO.Path.IndependentSamples M I J a H) ∨
       (¬FiniteSlices M ∧ ∃ j i, M.mem j J ∧ M.mem i (read M S₀ j) ∧
         Positive M (extended M I) (changed M I a (read M H j) i) ∧
         ¬Project.Hit M I a (read M H j) i ∧
         Typical M (erase M I i) (fun r =>
           let Z := inserted M I a (read M H j) i r
           let x := row M a i
           isMap M Z ∧ DiffuseLaw Z x ∧ wide Z x ∧ ¬light Z x ∧
           AE M (fun t => wide Z (join x t) ∧ ¬light Z (join x t) ∧ Breakdown Z (join x t))))) := by
  obtain ⟨S₀,_,s,e,l,_,_,_,_,_,_,_,b⟩ := family_progress ad c q a f
  refine ⟨S₀,s,e,l,b.imp And.right ?_⟩
  rintro ⟨p,j,i,h,u,v⟩
  exact ⟨p,j,i,h,u,v.2.1,v.2.2.1,anchored_fibers ad c (f _ h) v⟩

/-- Literal receiving edge for the separate finite-slice supplier.
Only this theorem here takes FiniteSlices as an explicit assumption. -/
theorem from_actual_slices (ad : AD M) (sl : IU222FO.FiniteSlices M)
    (c : CountableIn M I) (q : CountableIn M J) (a : M.obj) (f : IU223FO.Family M I J H) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Least M I J a H S₀ ∧
      Pattern M I J a H S₀ ∧ Intrinsic M I J a H S₀ ∧ Pairs M I J a H S₀ ∧
      (Pairwise M I J a H ↔ Apart M J S₀) ∧
      (Pairwise M I J a H → Samples M I J a H) ∧ IU223FO.Path.IndependentSamples M I J a H := by
  obtain ⟨S₀,_,e,l,b⟩ := common_lower_or_wide ad c q a f
  exact ⟨S₀,((b.resolve_right (fun z => z.1 sl))).1,e,l,
    (b.resolve_right (fun z => z.1 sl)).2⟩

theorem fixed_base_progress (M : Model.{u}) (ad : AD M) :
    ((∀ (Y : M.obj) (x : Real M), isMap M Y → DiffuseLaw Y x →
      charged Y x (degree x) ∧ recovers Y x) ∧
      ∀ I J a H, CountableIn M I → CountableIn M J → IU223FO.Family M I J H →
        ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Least M I J a H S₀ ∧
          Pattern M I J a H S₀ ∧ Intrinsic M I J a H S₀ ∧ Pairs M I J a H S₀ ∧
          (Pairwise M I J a H ↔ Apart M J S₀) ∧
          (Pairwise M I J a H → Samples M I J a H) ∧ IU223FO.Path.IndependentSamples M I J a H) ∨
    (¬FiniteSlices M ∧ ∃ Y x, Breakdown (M:=M) Y x ∧
      ∀ P, Region M P → AE M (fun r => P r →
        ∀ B : M.obj, ∃ s, P s ∧ Project.value Y x s = Project.value Y x r ∧
          ∀ j : N M, s ≠ IU222FO.row M B j.v)) := by
  by_cases w : Whole M
  · exact .inl ⟨fun Y x f d => ⟨(fixed_test M ad).mp w Y x f d,
      listable_recovers ad f d ((whole_iff_light M ad).mp w Y x f d)⟩,w⟩
  obtain ⟨Y,x,f,d,t⟩ := (fixed_failure_iff M ad).mp (not_not.mp (mt (whole_iff M ad).mpr w))
  have v := unlisted_output ad f d t
  refine .inr ⟨mt (whole_from_finite_slices M ad) w,Y,x,breakdown ad
    (.inl ⟨_,cut_of_ad M ad⟩) f d t,fun P p => ?_⟩
  apply (v P p).imp
  intro r h u B
  obtain ⟨s,⟨e,g⟩,j⟩ := h u B
  exact ⟨s,e,g,j⟩

end IU223FO.Fixed
