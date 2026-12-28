import IU11121RowsPendingLimit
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

theorem BaseChange.standard (bc : BaseChange V W ι) (std : StandardApp V) (std' : StandardApp W)
    (f x) : W.app (ι f) (ι x) = ι (V.app f x) := by
  by_cases h : ∃! y, V.atPair f x y
  · obtain ⟨y,my,uniq⟩ := h
    rw [V.laws.application f x y my uniq]
    apply W.laws.application _ _ _ ((bc.edge _ _ _).mpr my)
    intro z mz
    obtain ⟨u,v,m,e,rfl⟩ := bc.entry mz
    have l := bc.inject e
    subst u
    exact congrArg ι (uniq _ m)
  rw [std f x h,bc.empty]
  apply std'
  rintro ⟨y,e,uniq⟩
  obtain ⟨u,v,m,l,rfl⟩ := bc.entry e
  have eq := bc.inject l
  subst u
  exact h ⟨v,m,fun _ k => bc.inject (uniq _ ((bc.edge _ _ _).mpr k))⟩

theorem BaseChange.inClosure (bc : BaseChange V W ι)
    (sub : ∀ z, V.mem z S → V.Map z L V.two) :
    InClosure W (ι L) (ι S) (ι w) ↔ InClosure V L S w := by
  refine ⟨?_,fun m => m.lift bc sub⟩
  rintro ⟨m,h⟩
  rw [← bc.two] at m
  have mw := bc.down_map m
  refine ⟨mw,?_⟩
  intro K fin
  obtain ⟨y,my,e⟩ := h _ ⟨(bc.sub _ _).mpr fin.1,bc.finite fin.2⟩
  obtain ⟨z,mz,rfl⟩ := (bc.members _ _).mp my
  refine ⟨z,mz,?_⟩
  intro i mi
  have eq := e _ ((bc.mem _ _).mpr mi)
  rw [bc.app (sub _ mz) (fin.1 _ mi),bc.app mw (fin.1 _ mi)] at eq
  exact bc.inject eq

def Keeps (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (G : V.obj) (H : W.obj) (C i : V.obj) :=
  ∀ a p, V.atPair C i a → V.mem p a → (W.mem (ι p) H ↔ V.mem p G)

theorem Keeps.cut (bc : BaseChange V W ι) (keep : Keeps V W ι G H₁ C i) :
    AtFilter W H₁ (ι C) (ι i) U₃ ↔ ∃ U, AtFilter V G C i U ∧ ι U = U₃ := by
  have step (a U) (e : V.atPair C i a)
      (eq : ∀ p, V.mem p U ↔ V.mem p G ∧ V.mem p a) (q) :
      W.mem q (ι U) ↔ W.mem q H₁ ∧ W.mem q (ι a) := by
    constructor
    · intro m
      obtain ⟨p,mp,rfl⟩ := (bc.members _ _).mp m
      obtain ⟨k,l⟩ := (eq _).mp mp
      exact ⟨(keep _ _ e l).mpr k,(bc.mem _ _).mpr l⟩
    rintro ⟨k,l⟩
    obtain ⟨p,mp,rfl⟩ := (bc.members _ _).mp l
    exact (bc.mem _ _).mpr ((eq _).mpr ⟨(keep _ _ e mp).mp k,mp⟩)
  constructor
  · rintro ⟨a,e,t⟩
    obtain ⟨j,A,k,l,rfl⟩ := bc.entry e
    have eq := bc.inject l
    subst j
    obtain ⟨U,u⟩ := intersection V.laws G A
    exact ⟨U,⟨A,k,u⟩,W.laws.ext _ _ fun _ => (step _ _ k u _).trans (t _).symm⟩
  rintro ⟨U,⟨A,k,u⟩,rfl⟩
  exact ⟨ι A,(bc.edge _ _ _).mpr k,step _ _ k u⟩

theorem Keeps.value (bc : BaseChange V W ι) (keep : Keeps V W ι G H₁ C i) :
    StageValue W H₁ (ι C) (ι i) (ι x) y₁ ↔ ∃ y, StageValue V G C i x y ∧ ι y = y₁ := by
  constructor
  · rintro ⟨U,a,v⟩
    obtain ⟨t,h,rfl⟩ := (keep.cut bc).mp a
    exact ⟨_,⟨t,h,evaluated _ _ _⟩,(bc.eval t x).trans ((evaluated _ _ _).unique v)⟩
  rintro ⟨y,⟨t,h,v⟩,rfl⟩
  exact ⟨_,(keep.cut bc).mpr ⟨t,h,rfl⟩,v.lift bc⟩

end
end IU11121.Spectra.FreshRows
