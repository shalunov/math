import F223Dichotomy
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
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}

variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}
open IU223FO.Project

def Shared (M : Model.{u}) (S₀ U i : M.obj) :=
  ∀ j, M.mem j U → M.mem i (read M S₀ j)

def Defect (M : Model.{u}) (I a H S₀ U : M.obj) :=
  ∃ i j, Shared M S₀ U i ∧ M.mem j U ∧ AtSite M I a (read M H j) i

theorem simultaneous_bounds (ad : AD M) (c : CountableIn M I) (f : IU223FO.Family M I J H)
    (s : Factors M I J a H S₀) (k : Computed M I J a H S₀ K)
    (v : Domain M I J a H S₀ K r) (b : M.sub U J) (ne : ∃ j, M.mem j U) :
    (Overlap M K U → Common M I a H U r) ∧
    (Common M I a H U r → Overlap M S₀ U) ∧
    (∀ i, Shared M S₀ U i → ¬Common M I a H U r →
      ∃ j, M.mem j U ∧ AtSite M I a (read M H j) i) := by
  refine ⟨(bounds v b ne).1,(bounds v b ne).2,fun i l t => ?_⟩
  obtain ⟨j,h,g⟩ := gap_common ad c f s k v b ne l t
  exact ⟨j,h,site ad g⟩

/-- If equality of the actual laws fails to identify the pattern of
essential masks, the exceptional site belongs to the larger pattern's
own presentation. Both input domains may be arbitrary. -/
theorem law_bounds {I' b H' S' K' : M.obj} (ad : AD M) (c : CountableIn M I)
    (c' : CountableIn M I') (f : IU223FO.Family M I J H) (g : IU223FO.Family M I' J H')
    (s : Factors M I J a H S₀) (k : Computed M I J a H S₀ K)
    (v : Typical M I (Domain M I J a H S₀ K))
    (w : Typical M I' (Domain M I' J b H' S' K'))
    (e : law M I J a H = law M I' J b H') (sub : M.sub U J) (ne : ∃ j, M.mem j U)
    (z : Overlap M S₀ U) (t : ¬Overlap M S' U) : Defect M I a H S₀ U := by
  obtain ⟨i,h⟩ := z
  apply byContradiction
  intro none
  apply t
  have y : Typical M I (Common M I a H U) := by
    apply v.imp
    intro r _ u
    apply byContradiction
    intro n
    obtain ⟨j,hj,p⟩ := (simultaneous_bounds ad c f s k u sub ne).2.2 i h n
    exact none ⟨i,j,h,hj,p⟩
  obtain ⟨_,_,a,l⟩ := witness c' (typical_pair w ((common_tests f g e sub).mp y))
  exact (bounds a sub ne).2 l

def PairDefect (M : Model.{u}) (I a H S₀ j k : M.obj) :=
  ∃ i, M.mem i (read M S₀ j) ∧ M.mem i (read M S₀ k) ∧
    (AtSite M I a (read M H j) i ∨ AtSite M I a (read M H k) i)

theorem pair_bounds (ad : AD M) (c : CountableIn M I) (f : IU223FO.Family M I J H)
    (s : Factors M I J a H S₀) (k₀ : Computed M I J a H S₀ K)
    (v : Typical M I (Domain M I J a H S₀ K)) (hj : M.mem j J) (hk : M.mem k J)
    (p : PairLaw M I a (read M H j) (read M H k)) :
    Disjoint M (read M S₀ j) (read M S₀ k) ∨ PairDefect M I a H S₀ j k := by
  apply or_iff_not_imp_right.mpr
  intro u i b d
  exact u ⟨i,b,d,(gap_pair ad c f s k₀ v hj hk p b d).imp (site ad) (site ad)⟩

theorem joint_bounds (ad : AD M) (c : CountableIn M I) (f : IU223FO.Family M I J H)
    (s : Factors M I J a H S₀) (k₀ : Computed M I J a H S₀ K)
    (v : Typical M I (Domain M I J a H S₀ K)) (p : Pairwise M I J a H) :
    (Apart M J S₀ ∧ Samples M I J a H) ∨
    ∃ j k, M.mem j J ∧ M.mem k J ∧ j ≠ k ∧ PairDefect M I a H S₀ j k := by
  apply or_iff_not_imp_right.mpr
  intro no
  have h : Apart M J S₀ := fun j k hj hk e =>
    (pair_bounds ad c f s k₀ v hj hk (p _ _ hj hk e)).resolve_right (fun b => no ⟨j,k,hj,hk,e,b⟩)
  exact ⟨h,apart_samples ad c f s h⟩

end IU223FO.Fixed
