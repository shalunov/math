import IU11121RowsPositiveImage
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

theorem streams_to_interval (std : StandardApp V) (sq : ProdSet V.toSets V.two V.omega K)
    (law : Data V K X b c g μ) (streams : Data V V.omega Y e t u ν)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q)
    (rank : Ranks V Y e ν l) (unit : OpenUnit V (V.app ν Y) i)
    (lb : Leb V.toSets i B v) (prod : Product V.toSets i B i B S d)
    (base : Distribution V Y e ν l i B v)
    (dist : Distribution V X b μ z S d ρ) (raw : SquareRead V X p q l z)
    (graphs : FullGraphs V X b μ Y e ν p q) (read : StreamReading V X b μ Y e p q) :
    PlaneGN V i B v S d ρ ∧ PositiveReading V i B S d ρ := by
  obtain ⟨f,reader,back⟩ := rank_reader streams rank lb.1 unit
  obtain ⟨o,mo⟩ := inhabited_of_ne (V:=V) (interval_standard lb).1
  obtain ⟨C,clip,ec⟩ := clipped_rank streams rank lb.1 unit mo
  refine ⟨?_,positive_reading std sq law streams left right rank unit lb prod
    dist raw reader back clip ec read⟩
  intro A sub tr
  obtain ⟨D₀,rr⟩ := ranked_relation std X p q C A
  have mp : V.Map p X Y := by obtain ⟨_,a,_⟩ := left;exact a.mp
  have an := clipped_trace std streams rank unit base mp reader back clip ec rr tr
  obtain ⟨H,mh,zh,cov⟩ := axis_null_hull std sq law streams left right graphs
    (fun _ m => ((rr _).mp m).1) an
  exact plane_lift std sq law streams left right rank unit lb prod dist raw
    reader back clip ec rr sub mh zh cov

theorem spectra_from_streams (con : ConZFC) (V : ZFCModel.{0}) [Countable V.obj]
    (std : StandardApp V)
    (tests : ∀ K X b c g μ Y e t u ν p q, ProdSet V.toSets V.two V.omega K →
      Data V K X b c g μ → Data V V.omega Y e t u ν →
      Axis V K X Y V.empty p → Axis V K X Y V.one q →
      FullGraphs V X b μ Y e ν p q ∧ StreamReading V X b μ Y e p q) : ThreeModels := by
  obtain ⟨i,B,v,S,d,ρ,plane⟩ := IU11121.Spectra.Recursive.law V
  obtain ⟨K,X,b,μ,z,Y,e,t,u,ν,l,streams,rank,unit,lb,base,sq,fair,prod,
    dist,_,_,p,q,left,right,raw⟩ := plane.2.2.2.2
  obtain ⟨K',X',b',c,g,μ',P⟩ := internal_product V V.two
  obtain ⟨rfl,rfl,rfl,rfl⟩ := fair_unique fair P.complete
  obtain ⟨graphs,read⟩ := tests _ _ _ _ _ _ _ _ _ _ _ _ _ sq P.asData streams left right
  obtain ⟨gn,pr⟩ := streams_to_interval std sq P.asData streams left right rank unit lb
    prod base dist raw graphs read
  exact spectra_from_tests con V plane gn pr

end
end IU11121.Spectra.FreshRows
