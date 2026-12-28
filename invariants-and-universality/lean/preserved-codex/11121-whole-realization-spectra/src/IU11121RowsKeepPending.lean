import IU11121RowsKeeps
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

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

theorem Keeps.tape (bc : BaseChange V W ι) (keep : Keeps V W ι G H₁ C i) :
    TapeValue W H₁ (ι C) (ι f) (ι i) y₁ ↔ ∃ y, TapeValue V G C f i y ∧ ι y = y₁ := by
  constructor
  · rintro ⟨q,t,e,l⟩
    obtain ⟨j,a,k,u,v⟩ := bc.entry e
    obtain ⟨q,t,rfl,rfl,rfl⟩ := bc.unpair v
    have eq := bc.inject u
    subst j
    obtain ⟨y,h,rfl⟩ := (keep.value bc).mp l
    exact ⟨y,⟨q,t,k,h⟩,rfl⟩
  rintro ⟨y,⟨q,t,e,l⟩,rfl⟩
  exact ⟨ι q,ι t,by rw [← bc.ordered];exact (bc.edge _ _ _).mpr e,
    (keep.value bc).mpr ⟨y,l,rfl⟩⟩

theorem BaseChange.sameBits (bc : BaseChange V W ι) (std : StandardApp V) (std' : StandardApp W) :
    SameBits W (ι H) (ι x) (ι y) ↔ SameBits V H x y := by
  constructor
  · intro a i mi
    have e := a _ ((bc.mem _ _).mpr mi)
    rw [bc.standard std std',bc.standard std std'] at e
    exact bc.inject e
  intro a i mi
  obtain ⟨j,mj,rfl⟩ := (bc.members _ _).mp mi
  rw [bc.standard std std',bc.standard std std',a _ mj]

theorem BaseChange.pending (bc : BaseChange V W ι) (std : StandardApp V) (std' : StandardApp W)
    (keep : ∀ j, V.mem j I → V.mem j i → Keeps V W ι G H₁ C j)
    (sz : ∀ z, V.mem z S → V.Map z L V.two) :
    Pending W H₁ (ι C) (ι I) (ι L) (ι h) (ι f) (ι i) (ι S) (ι w) ↔ Pending V G C I L h f i S w := by
  unfold Pending
  rw [bc.inClosure sz]
  apply and_congr_right
  intro _
  constructor
  · intro a j mj ji
    obtain ⟨y,H,k,t,l⟩ := a _ ((bc.mem _ _).mpr mj) ((bc.mem _ _).mpr ji)
    obtain ⟨u,v,uv,e,rfl⟩ := bc.entry k
    have eq := bc.inject e
    subst u
    obtain ⟨w,tw,rfl⟩ := ((keep _ mj ji).tape bc).mp t
    exact ⟨w,v,uv,tw,(bc.sameBits std std').mp l⟩
  intro a j mj ji
  obtain ⟨t,mt,rfl⟩ := (bc.members _ _).mp mj
  have ti := (bc.mem _ _).mp ji
  obtain ⟨y,H,k,ty,l⟩ := a _ mt ti
  exact ⟨ι y,ι H,(bc.edge _ _ _).mpr k,((keep _ mt ti).tape bc).mpr ⟨y,ty,rfl⟩,
    (bc.sameBits std std').mpr l⟩

theorem pending_prefix (pr : Forcing.Prefix V.toSets f k r) (sub : V.sub i k) :
    Pending V G C I L h r i S w ↔ Pending V G C I L h f i S w := by
  refine and_congr Iff.rfl ?_
  unfold AgreePast TapeValue
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun m =>
    exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr ((prefix_at pr).trans (and_iff_left (sub _ m))) Iff.rfl

end
end IU11121.Spectra.FreshRows
