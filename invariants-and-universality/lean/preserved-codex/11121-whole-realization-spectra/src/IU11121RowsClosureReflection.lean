import IU11121RowsCaptureTraces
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

variable {θ : Formula}

theorem WideClosure.room (wide : WideClosure V f d) (sm : V.AtMost I V.omega) :
    ∃ K, V.mem K d ∧ V.mem (V.app f K) d ∧ ∀ i, V.mem i I → V.mem i d → V.mem i K := by
  obtain ⟨B,sub,t⟩ := countable_pair_union sm (countable_one V V.omega)
  obtain ⟨X,x⟩ := V.cut B (V.env d) (fun z => V.mem (z 0) (z 1)) (by sets16410)
  have mw : V.mem V.omega X := (x _).mpr ⟨(t _).mpr (.inr
    ((Forcing.singleton_iff V.laws _ _).mpr rfl)),wide.1⟩
  have sx := ZFCModel.trans (sub_bound (show V.sub X B from fun _ m => ((x _).mp m).1)) sub
  obtain ⟨g,mg,onto⟩ := onto_of_small sx ⟨_,mw⟩
  have md : V.Map g V.omega d := ⟨mg.1,fun _ m =>
    ⟨((x _).mp (mg.2 _ m).1).2,(mg.2 _ m).2⟩⟩
  obtain ⟨K,k,h,b⟩ := wide.2 _ md
  refine ⟨K,k,h,?_⟩
  intro i mi hi
  obtain ⟨n,mn,rfl⟩ := onto i ((x _).mpr ⟨(t _).mpr (.inl mi),hi⟩)
  exact b _ mn

theorem reflect_run [Countable V.obj] (it : MeasuredIteration V Z V.omegaTwo)
    (book : ScaleBook it)
    (fr : MoveFormula .random φ) (fs : MoveFormula .star ψ) (cc : AboveFormula θ)
    (gch : V.GCH) (alph : StemAlphabet V A) (clock : CellClock V C R)
    (req : CellRequirements it book R U)
    (cap : ∀ K, V.mem K V.omegaTwo → Capture it book φ ψ θ A U R H K (V.app f K))
    (md : V.mem d V.omegaTwo) (wide : WideClosure V f d)
    (hp : it.order.valid p) (mp : V.mem p H) :
    ∃ q g X I, V.mem q H ∧ LayerSchedule it book q X A U g ∧
      ScheduleSupport V g I ∧ V.sub I d ∧ ∃ s, Forcing.Refines it.order s p ∧
        Forcing.Refines it.order s q := by
  have two := next_inf (V:=V) (next_inf ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec)
    V.laws.omegaTwo_spec
  obtain ⟨h,Y,S,sc,sup,sub,sm⟩ := plain_schedule (book:=book) two alph req.1 hp
  obtain ⟨K,mk,mk',bound⟩ := wide.room sm
  have ord := V.laws.omegaTwo_spec.1.1
  have mk2 := ord.1 _ md _ mk
  obtain ⟨L,_,letters⟩ := trace_alphabet gch mk2 alph.1
  obtain ⟨T,_,_,left⟩ := sc.1.trace_code θ R U alph.1 (ord_mem ord mk2).1 letters.choose_spec.1
  have loc : LocatedRun it book φ ψ θ A U R p K T V.omegaTwo :=
    ⟨h,Y,S,(written_iff fr fs cc book).mpr sc,sup,sub,left⟩
  obtain ⟨q,mq,g,X,I,j,m,t,r⟩ := cap _ mk2 T ⟨p,mp,loc⟩
  have s' := (written_iff fr fs cc book).mp j
  have si := join_sub (V:=V) t ((ord_mem ord md).1 _ mk')
  refine ⟨q,g,X,I,mq,s',m,si,?_⟩
  exact sc.compatible s' clock req cc left r
    (fun i a b => bound i ((sup i).mpr a) (si _ ((m i).mpr b)))

end
end IU11121.Spectra.FreshRows
