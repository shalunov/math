import IU11121RowsPatternTail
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

theorem PatternRead.hit [Countable V.obj] (r : PatternRead D₀ book p L Y)
    (gen : Generic D₀.order G₀) (gp : p ∈ G₀) :
    ∃ t f w, t ∈ G₀ ∧ V.mem f L ∧ V.atPair Y f w ∧ Shows D₀ book t f ∧ w ∈ G₀ := by
  obtain ⟨φ,c⟩ := UniversalCode.aboveC 0 1
  obtain ⟨C,cut⟩ := V.cut D₀.presentation.carrier (push L (push Y (push J
    (push book.conditions (push book.edges (V.env D₀.presentation.edges))))))
    (fun z => ∃ f w, V.mem f (z 1) ∧ V.atPair (z 2) f w ∧
      ShowCode V φ (z 3) (z 4) (z 5) (z 0) f ∧ V.atPair (z 6) (z 0) w)
    (by repeat' first | apply showD | apply D.atPair | apply D.atom | apply D.both | apply D.some)
  obtain ⟨t,gt,mt⟩ := meet_below (D:=C) gen gp (by
    intro a ap
    obtain ⟨b,f,w,ba,mf,uw,h,bw⟩ := r a ap
    exact ⟨b,ba,(cut _).mpr ⟨(D₀.presentation.valid _).mpr ba.1,f,w,mf,uw,
      (shows_iff book c ba.1).mpr h,(D₀.presentation.edge _ _).mpr bw⟩⟩)
  obtain ⟨f,w,mf,fw,obs,le⟩ := ((cut _).mp mt).2
  exact ⟨t,f,w,gt,mf,fw,(shows_iff book c (gen.valid _ gt)).mp obs,
    gen.weaker _ gt _ ((D₀.presentation.edge _ _).mp le)⟩

theorem PatternRead.fix_value [Countable V.obj] (r : PatternRead D₀ book p L Y)
    (tab : Patterns V A F D L Y) (gen : Generic D₀.order G₀) (gp : p ∈ G₀)
    (mf : V.mem f L) (gt : t ∈ G₀) (seen : Shows D₀ book t f) :
    V.app Y f ∈ G₀ := by
  obtain ⟨s,h,w,gs,mh,e,obs,gw⟩ := r.hit gen gp
  obtain ⟨v,gv,vs,vt⟩ := gen.directed _ gs _ gt
  obtain rfl := tab.det (seen.stronger vt) (obs.stronger vs) (gen.valid _ gv) mf mh
  rwa [map_at tab.2.2.1 e]

end
end IU11121.Spectra.FreshRows
