import IU11121RowsGenericThinning
import IU11121RowsTraceMass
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

theorem BaseChange.rational (h : BaseChange V W ι) (m : IU11121.PosRat V.toSets x) :
    IU11121.PosRat W.toSets (ι x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos m
  rw [frac,h.ordered]
  exact positive (h.int_pos ha) (h.int_pos hb)

theorem BaseChange.rational_down (h : BaseChange V W ι) (m : IU11121.PosRat W.toSets x₁) :
    ∃ x, IU11121.PosRat V.toSets x ∧ ι x = x₁ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos m
  obtain ⟨i,mi,ei⟩ := h.naturals a.num
  obtain ⟨j,mj,ej⟩ := h.naturals b.num
  let u : Iℕ V := ⟨i,mi⟩
  let v : Iℕ V := ⟨j,mj⟩
  have e : h.integer u = a := Subtype.ext ei
  have d : h.integer v = b := Subtype.ext ej
  have iu : 0 < u := by
    apply ProductSpace.N.lt.mpr
    apply (h.mem _ _).mp
    change W.mem (ι V.empty) (ι i)
    rw [h.empty,ei]
    exact ProductSpace.N.lt.mp ha
  have jv : 0 < v := by
    apply ProductSpace.N.lt.mpr
    apply (h.mem _ _).mp
    change W.mem (ι V.empty) (ι j)
    rw [h.empty,ej]
    exact ProductSpace.N.lt.mp hb
  exact ⟨_,positive iu jv,by rw [← e,← d];exact h.ordered i j⟩

theorem BaseChange.rational_lt (h : BaseChange V W ι)
    (px : IU11121.PosRat V.toSets x) (py : IU11121.PosRat V.toSets y) :
    IU11121.RatLT W.toSets (ι x) (ι y) ↔ IU11121.RatLT V.toSets x y := by
  obtain ⟨a,b,_,hb,rfl⟩ := read_pos px
  obtain ⟨l,m,_,hm,rfl⟩ := read_pos py
  rw [show ι (frac a b) = frac (h.integer a) (h.integer b) from h.ordered _ _,
    show ι (frac l m) = frac (h.integer l) (h.integer m) from h.ordered _ _,
    frac_lt (h.int_pos hb) (h.int_pos hm),frac_lt hb hm,ProductSpace.N.lt,
    h.multiply (n:=h.integer a) (m:=h.integer m) (α:=a) (β:=m) rfl rfl,
    h.multiply (n:=h.integer l) (m:=h.integer b) (α:=l) (β:=b) rfl rfl,h.mem]
  exact ProductSpace.N.lt.symm

theorem BaseChange.cut (h : BaseChange V W ι) (cx : IU11121.Cut V.toSets x) :
    IU11121.Cut W.toSets (ι x) := by
  obtain ⟨a,pa,no⟩ := cx.1
  refine ⟨⟨_,h.rational pa,fun m => no ((h.mem _ _).mp m)⟩,?_,?_⟩
  · intro t mt
    obtain ⟨q,mq,rfl⟩ := (h.members _ _).mp mt
    obtain ⟨pq,r,mr,lt⟩ := cx.2.1 _ mq
    exact ⟨h.rational pq,_,(h.mem _ _).mpr mr,(h.rational_lt pq (cx.2.1 _ mr).1).mpr lt⟩
  intro t u pt mu lt
  obtain ⟨q,pq,rfl⟩ := h.rational_down pt
  obtain ⟨r,mr,rfl⟩ := (h.members _ _).mp mu
  exact (h.mem _ _).mpr (cx.2.2 _ _ pq mr ((h.rational_lt pq (cx.2.1 _ mr).1).mp lt))

end
end IU11121.Spectra.FreshRows
