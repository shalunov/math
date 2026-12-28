import IU11121RowsReadingData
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

variable {G₃ D₃ : W.obj}

theorem ReadingData.stems (d : ReadingData V K J X b L I B C R T Q E A F f h v S U)
    (win : ReadingWindows V J H I B C R T E A f h v S U)
    (ctx : ReadContext pt X b c g μ) (std : StandardApp W)
    (bd : FinalBoard W G₃ D₃ (ι L) (ι I) (ι B) (ι C) (ι R) (ι T) (ι E) (ι A) (ι F) H₁) :
    ∀ i, V.mem i I → ∀ x, V.mem x B →
      ReadsAt pt (fun z => Forecast V f z i x) (BoardStem W G₃ D₃ (ι L) (ι i) (ι x)) := by
  apply read_induction pt std I B f G₃ D₃ (ι L) win.trace.stem
  intro i mi earlier x mx
  by_cases me : V.mem i E
  · have mie := (pt.bc.mem _ _).mpr me
    obtain ⟨p,F',board,deck,digit⟩ := bd.decode _ mie
    have sub : W.sub p (ι C) := fun _ m => ((deck _).mp m).1
    have row : RowRead pt K X b c g μ C E A h S U i p := by
      refine ⟨ctx,d.tests,win.trial,me,sub,?_⟩
      intro a ma
      have t := trace_read ctx d.input.trace win.trace mi (BoardStem W G₃ D₃ (ι L)) earlier ma
      exact t.congr (fun z m => ((d.book i me z (ctx.sub _ m) a).trans (and_iff_right ma)).symm)
        ((deck _).trans (and_iff_right ((pt.bc.mem _ _).mpr ma))).symm
    have spec (z) (m : V.mem z H) := d.pred.test mi me (ctx.sub z m) mx
      (d.book _ me _ (ctx.sub _ m))
    have w := (win.trace.stem _ mi _ mx).congr spec
    obtain ⟨a,y,mA,mf⟩ := d.input.trial
    refine (row.entire (mf _ me) (d.sub _ mx) w).congr (fun _ m => (spec _ m).symm) ?_
    rw [pt.bc.app mA me] at digit
    constructor
    · intro k
      exact ⟨(pt.bc.mem _ _).mpr (d.input.support _ mi),F',board,
        fun _ l => (digit _).mpr (k _ l)⟩
    rintro ⟨_,F'',r,u⟩ z m
    obtain rfl := bd.det _ mie _ _ r board
    exact (digit _).mp (u _ m)
  exact (ReadsAt.const pt (V.atPair F i x)).congr
    (fun _ m => (d.pred.static mi me (ctx.sub _ m) mx).symm)
    ((pt.bc.edge _ _ _).symm.trans (bd.fixed _ ((pt.bc.mem _ _).mpr mi)
      (fun k => me ((pt.bc.mem _ _).mp k)) _ ((pt.bc.mem _ _).mpr mx)))

theorem ReadingData.readback (d : ReadingData V K J X b L I B C R T Q E A F f h v S U)
    (win : ReadingWindows V J H I B C R T E A f h v S U)
    (ctx : ReadContext pt X b c g μ) (std : StandardApp W)
    (bd : FinalBoard W G₃ D₃ (ι L) (ι I) (ι B) (ι C) (ι R) (ι T) (ι E) (ι A) (ι F) H₁)
    (mn : V.mem n V.omega) :
    ReadsAt pt (fun z => V.mem z (V.app v n))
      (Posted W (BoardStem W G₃ D₃ (ι L)) (ι Q) (ι n)) :=
  post_read ctx win.trace.patterns d.input.posts d.post mn (win.post _ mn)
    (BoardStem W G₃ D₃ (ι L)) (d.stems win ctx std bd)

end
end IU11121.Spectra.FreshRows
