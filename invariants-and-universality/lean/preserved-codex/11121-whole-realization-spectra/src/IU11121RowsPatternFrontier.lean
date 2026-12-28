import IU11121RowsPatternCode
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

theorem Patterns.range (tab : Patterns V A F D L Y) :
    ∃ B, V.sub B D ∧ V.AtMost B V.omega ∧ ∀ f w, V.atPair Y f w → V.mem w B := by
  obtain ⟨B,rd⟩ := V.cut D (V.env Y) (fun z => ∃ f, V.atPair (z 1) f (z 0)) (by sets16410)
  have m := tab.2.2.1
  obtain ⟨n,mn,eq⟩ := tab.1
  refine ⟨B,fun _ t => ((rd _).mp t).1,?_,fun f w h => (rd _).mpr ⟨(pair_domain m h).2,f,h⟩⟩
  apply image_small m (ZFCModel.trans (small_of_equinum eq) (sub_bound (V.omega_ord.1 _ mn)))
  intro y my
  obtain ⟨f,t⟩ := ((rd _).mp my).2
  exact ⟨f,(pair_domain m t).1,map_at m t⟩

theorem pattern_frontier [Countable V.obj] (d : MeasuredIteration V Z J)
    (book : ScaleBook d) (mj : V.mem j J) (P : Presentation (d.stages j).forcing)
    (covers : ∀ f w, V.atPair Y f w → V.mem w B) (pr : PatternPrefix d book j u L Y) :
    ∃ A g, V.Map g A B ∧ ApartConditions V P.edges A ∧
      (∀ a, V.mem a A → ∃ f b, V.mem f L ∧ V.atPair Y f (V.app g a) ∧ Shows d book a f ∧
        Forcing.Prefix V.toSets (V.app g a) j b ∧ Forcing.Refines (d.stages j).forcing a b) ∧
      ∀ G, Generic (d.stages j).forcing G → u ∈ G → ∃ a ∈ G, V.mem a A := by
  obtain ⟨φ,c⟩ := UniversalCode.aboveC 0 1
  obtain ⟨R,rr⟩ := V.relate P.carrier B
    (push L (push Y (push J (push book.conditions (push book.edges (push j (V.env P.edges)))))))
    (fun z => ∃ f b, V.mem f (z 2) ∧ V.atPair (z 3) f (z 1) ∧
      ShowCode V φ (z 4) (z 5) (z 6) (z 0) f ∧ Forcing.Prefix V.toSets (z 1) (z 7) b ∧
      V.atPair (z 8) (z 0) b) (by
        repeat' first | apply showD | apply prefixD | apply D.atPair | apply D.atom |
          apply D.both | apply D.some)
  obtain ⟨D,r⟩ := V.cut P.carrier (push B (V.env R))
    (fun z => ∃ w, V.mem w (z 1) ∧ V.atPair (z 2) (z 0) w) (by sets16410)
  obtain ⟨A,sub,anti,meet⟩ := relative_frontier P u
    (D:=D) (fun _ m => (P.valid _).mp ((r _).mp m).1) (by
      intro v vu
      obtain ⟨a,f,w,b,av,mf,t,s,pb,ab⟩ := pr _ vu
      have ma := (P.valid _).mpr av.1
      have mw := covers _ _ t
      refine ⟨a,av,(r _).mpr ⟨ma,w,mw,(rr.2 _ _ ma mw).mpr ⟨f,b,mf,t,?_,pb,(P.edge _ _).mpr ab⟩⟩⟩
      exact (shows_iff book c (initial_inclusion d mj av.1).1).mpr s)
  obtain ⟨T,tr⟩ := V.relate A B (V.env R) (fun z => V.atPair (z 2) (z 0) (z 1)) (by sets16410)
  obtain ⟨g,mg,h⟩ := select tr (fun _ m => ((r _).mp (sub _ m)).2)
  refine ⟨A,g,mg,anti,?_,meet⟩
  intro a ma
  have m := ((r _).mp (sub a ma)).1
  obtain ⟨f,b,mf,t,seen,pb,ab⟩ := (rr.2 _ _ m (mg.2 _ ma).1).mp (h _ ma)
  exact ⟨f,b,mf,t,(shows_iff book c
    (initial_inclusion d mj ((P.valid _).mp m)).1).mp seen,pb,(P.edge _ _).mp ab⟩

end
end IU11121.Spectra.FreshRows
