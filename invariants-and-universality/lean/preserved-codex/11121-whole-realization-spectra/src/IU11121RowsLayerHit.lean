import IU11121RowsCellRequirements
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

theorem PatternPrefix.hit [Countable V.obj] (read : PatternPrefix D₀ book i u L Y)
    (mi : V.mem i J) (gen : Generic (D₀.stages i).forcing G₀) (gu : u ∈ G₀) :
    ∃ t f w b, t ∈ G₀ ∧ V.mem f L ∧ V.atPair Y f w ∧ Shows D₀ book t f ∧
      Forcing.Prefix V.toSets w i b ∧ b ∈ G₀ := by
  obtain ⟨φ,c⟩ := UniversalCode.aboveC 0 1
  let P := book.table.code i mi
  obtain ⟨C,cut⟩ := V.cut P.carrier (push L (push Y (push J
    (push book.conditions (push book.edges (push P.edges (V.env i)))))))
    (fun z => ∃ f w b, V.mem f (z 1) ∧ V.atPair (z 2) f w ∧
      ShowCode V φ (z 3) (z 4) (z 5) (z 0) f ∧ Forcing.Prefix V.toSets w (z 7) b ∧
      V.atPair (z 6) (z 0) b)
    (by repeat' first | apply prefixD | apply showD | apply D.atPair | apply D.atom |
          apply D.both | apply D.some)
  obtain ⟨t,gt,mt⟩ := meet_below (D:=C) gen gu (by
    intro v vu
    obtain ⟨a,f,w,b,av,mf,uw,h,pb,ab⟩ := read v vu
    exact ⟨a,av,(cut _).mpr ⟨(P.valid _).mpr av.1,f,w,b,mf,uw,
      (shows_iff book c (initial_inclusion D₀ mi av.1).1).mpr h,pb,(P.edge _ _).mpr ab⟩⟩)
  obtain ⟨f,w,b,mf,fw,obs,pb,le⟩ := ((cut _).mp mt).2
  exact ⟨t,f,w,b,gt,mf,fw,(shows_iff book c (initial_inclusion D₀ mi
    (gen.valid _ gt)).1).mp obs,pb,gen.weaker _ gt _ ((P.edge _ _).mp le)⟩

theorem PatternPrefix.follow [Countable V.obj] (read : PatternPrefix D₀ book i u L Y)
    (mi : V.mem i J) (tab : Patterns V A F D L Y)
    (gen : Generic (D₀.stages i).forcing G₀) (gu : u ∈ G₀)
    (mf : V.mem f L) (gt : t ∈ G₀) (seen : Shows D₀ book t f)
    (fw : V.atPair Y f w) (pb : Forcing.Prefix V.toSets w i b) :
    b ∈ G₀ := by
  obtain ⟨s,h,w',b',gs,mh,e,obs,pr,gb⟩ := read.hit mi gen gu
  obtain ⟨v,gv,vs,vt⟩ := gen.directed _ gs _ gt
  obtain rfl := tab.det (seen.stronger (initial_refines D₀ mi vt))
    (obs.stronger (initial_refines D₀ mi vs)) (initial_inclusion D₀ mi (gen.valid _ gv)).1 mf mh
  obtain rfl := (map_at tab.2.2.1 fw).symm.trans (map_at tab.2.2.1 e)
  rwa [unique_prefix V.laws pb pr]

end
end IU11121.Spectra.FreshRows
