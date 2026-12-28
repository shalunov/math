import IU11121RowsRationalChange
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {Z' b' c' g' μ' : W.obj}

theorem BaseChange.weight (h : BaseChange V W ι) (pb : 0 < β) (wt : Weight α β x) :
    Weight (h.integer α) (h.integer β) (ι x) := by
  rcases (ProductSpace.N.nonneg α).eq_or_lt with eq|pa
  · subst α
    obtain ⟨z,hz⟩ := low_set (0 : Iℕ W) (h.integer β)
    rw [weight_zero pb wt,h.empty,← weight_zero (h.int_pos pb) hz,
      show h.integer 0 = 0 from Subtype.ext h.empty]
    exact hz
  have cmp (q) (pq : IU11121.PosRat V.toSets q) :
      IU11121.RatLT W.toSets (ι q) (frac (h.integer α) (h.integer β)) ↔
      IU11121.RatLT V.toSets q (frac α β) := by
    rw [← show ι (frac α β) = frac (h.integer α) (h.integer β) from h.ordered _ _]
    exact h.rational_lt pq (positive pa pb)
  intro q
  constructor
  · intro m
    obtain ⟨u,mu,rfl⟩ := (h.members _ _).mp m
    obtain ⟨pu,lt⟩ := (wt _).mp mu
    exact ⟨h.rational pu,(cmp _ pu).mpr lt⟩
  rintro ⟨pq,lt⟩
  obtain ⟨u,pu,rfl⟩ := h.rational_down pq
  exact (h.mem _ _).mpr ((wt _).mpr ⟨pu,(cmp _ pu).mp lt⟩)

theorem BaseChange.finite_space (h : BaseChange V W ι) (fin : FiniteSet V K)
    (sp : Space V K X) : Space W (ι K) (ι X) := by
  intro u
  rw [← h.two]
  constructor
  · intro m
    obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp m
    exact h.map ((sp _).mp mx)
  intro m
  obtain ⟨x,mx,rfl⟩ := h.finite_map (h.finite fin) m
  exact (h.mem _ _).mpr ((sp _).mpr mx)

theorem BaseChange.table (h : BaseChange V W ι) (fin : FiniteSet V K)
    (tab : Table V K S A) : Table W (ι K) (ι S) (ι A) := by
  intro u
  rw [← h.two]
  constructor
  · intro m
    obtain ⟨t,mt,rfl⟩ := (h.members _ _).mp m
    obtain ⟨mapt,x,mx,tx⟩ := (tab _).mp mt
    exact ⟨h.map mapt,_,(h.mem _ _).mpr mx,(h.sub _ _).mpr tx⟩
  rintro ⟨m,x,mx,ux⟩
  obtain ⟨t,mt,rfl⟩ := h.finite_map (h.finite fin) m
  obtain ⟨y,my,rfl⟩ := (h.members _ _).mp mx
  exact (h.mem _ _).mpr ((tab _).mpr ⟨mt,_,my,(h.sub _ _).mp ux⟩)

end
end IU11121.Spectra.FreshRows
