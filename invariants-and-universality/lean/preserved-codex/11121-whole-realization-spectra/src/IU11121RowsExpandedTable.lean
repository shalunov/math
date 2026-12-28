import IU11121RowsExpandFinite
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

def TableJoin (V : ZFCModel.{0}) (L U i L₁ Y₁ : V.obj) :=
  ∀ f, V.mem f L → ∀ x w, V.atPair (V.app U f) x w →
    ∃ g, V.mem g L₁ ∧ ExtendsAt V g f i x ∧ V.atPair Y₁ g w

theorem expanded_table (tab : Patterns V A F X L Y)
    (fam : BranchFamily V A D L U) (off : ¬V.mem i F) :
    ∃ L₁ Y₁, Patterns V A (V.adjoin F i) D L₁ Y₁ ∧ TableJoin V L U i L₁ Y₁ := by
  obtain ⟨M,s⟩ := V.map_space (V.adjoin F i) A
  obtain ⟨L₁,e⟩ := V.cut M (push L (push U (V.env i)))
    (fun z => ∃ w, ExpandedBy V (z 1) (z 2) (z 3) (z 0) w)
    (by apply ZFCModel.D.some;apply expandedD)
  have rule (g) : V.mem g L₁ ↔ V.Map g (V.adjoin F i) A ∧ ∃ w, ExpandedBy V L U i g w :=
    (e _).trans (and_congr (s _) Iff.rfl)
  obtain ⟨R,r⟩ := V.relate L₁ D (push L (push U (V.env i)))
    (fun z => ExpandedBy V (z 2) (z 3) (z 4) (z 0) (z 1)) (by apply expandedD)
  obtain ⟨Y₁,m,ev⟩ := select r (by
    intro g mg
    obtain ⟨w,t⟩ := ((rule _).mp mg).2
    obtain ⟨f,_,mf,fx,_⟩ := t.unpack fam
    obtain ⟨_,_,_,l,_⟩ := fam.2 _ mf
    exact ⟨w,(pair_domain l fx).2,t⟩)
  have val (g) (mg : V.mem g L₁) : ExpandedBy V L U i g (V.app Y₁ g) := ev _ mg
  have maps (g) (mg : V.mem g L₁) := ((rule _).mp mg).1
  refine ⟨L₁,Y₁,⟨expanded_finite tab fam (fun _ => (rule _).mp),maps,m,
    fun _ _ a b => expanded_opposed tab fam (maps _ a) (maps _ b) (val _ a) (val _ b)⟩,?_⟩
  intro f mf x w fx
  obtain ⟨_,mu⟩ := fam.1
  obtain ⟨_,sx,_,mt,_⟩ := fam.2 _ mf
  have mapf := tab.2.1 _ mf
  obtain ⟨g,mg,ex⟩ := extend_pattern mapf off (sx _ (pair_domain mt fx).1)
  have mem := (rule _).mpr ⟨mg,w,f,x,_,mf,(mu.2 _ mf).2,fx,ex⟩
  obtain ⟨a,b,ma,t,u⟩ := (val g mem).unpack fam
  obtain ⟨rfl,rfl⟩ := ExtendsAt.parent mapf (tab.2.1 _ ma) mg ex u
  have eq := (map_at mt t).symm.trans (map_at mt fx)
  exact ⟨g,mem,ex,eq ▸ (m.2 _ mem).2⟩

end
end IU11121.Spectra.FreshRows
