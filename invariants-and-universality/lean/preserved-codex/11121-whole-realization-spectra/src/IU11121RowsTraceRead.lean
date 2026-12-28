import IU11121RowsScanWindow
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

theorem trace_read (ctx : ReadContext pt X b c g μ) (tr : SmallTrace V I B T)
    (win : TraceWindows V J H I B C R T f) (mi : V.mem i I)
    (test : W.obj → W.obj → Prop)
    (earlier : ∀ j, V.mem j I → V.mem j i → ∀ u, V.mem u B →
      ReadsAt pt (fun z => Forecast V f z j u) (test (ι j) (ι u)))
    (mx : V.mem x C) :
    ReadsAt pt (fun z => Recurs V R T f z i x) (SampledCell W test (ι R) (ι T) (ι i) (ι x)) := by
  let t := fun j u => test (ι j) (ι u)
  have d : Question V X V.omega (fun n z => ∃ w, V.mem w T ∧ ScanSignal V R f z i x n w) :=
    V.relate V.omega X (push T (push R (push f (push i (V.env x)))))
      (fun e => ∃ w, V.mem w (e 2) ∧ ScanSignal V (e 3) (e 4) (e 1) (e 5) (e 6) (e 0) w)
      (by unfold ScanSignal QueryAt MatchesStems Forecast;solveTree11121 ctx.std)
  have w := (win.recurs _ mi _ mx).congr (fun _ _ => recurs_signal)
  refine (ctx.all (r₃:=fun n => ∃ u, V.mem u T ∧ ScanWith V t R i x n u) d w ?_).congr
    (fun _ _ => recurs_signal.symm) ((sampled_scan t).symm.trans (pt.bc.sampled test).symm)
  intro n mn
  apply ctx.some (r₃:=ScanWith V t R i x n) (question_signal ctx.std _ _ _ _ _ _ _)
    (win.scan _ mi _ mx _ mn)
  intro u mu
  by_cases eq : ∃ l y, u = V.ordered i (V.ordered l y)
  · obtain ⟨l,y,rfl⟩ := eq
    obtain ⟨S,sI,si,fs,my⟩ := trace_prior tr mu
    exact ((ReadsAt.const pt (V.mem l V.omega ∧ V.sub n l ∧ QueryAt V R (V.succ l) x)).and
      (ctx.matches win.patterns sI fs my t (fun j m => earlier j (sI _ m) (si _ m)))).congr
        (fun z _ => (ScanWith.pair (Forecast V f z)).symm) (ScanWith.pair t).symm
  exact (ReadsAt.const pt False).congr
    (fun z _ => iff_of_false id (ScanWith.off (Forecast V f z) eq))
    (iff_of_false id (ScanWith.off t eq))

theorem post_read (ctx : ReadContext pt X b c g μ)
    (win : PatternWindow V J H I B f) (post : SmallPosts V I B Q)
    (table : PostedTable V X b f Q h) (mn : V.mem n V.omega)
    (cl : OnWindow V J H (fun z => V.mem z (V.app h n))) (test : W.obj → W.obj → Prop)
    (read : ∀ i, V.mem i I → ∀ u, V.mem u B →
      ReadsAt pt (fun z => Forecast V f z i u) (test (ι i) (ι u))) :
    ReadsAt pt (fun z => V.mem z (V.app h n)) (Posted W test (ι Q) (ι n)) := by
  obtain ⟨_,mq⟩ := post.1
  let t := fun j u => test (ι j) (ι u)
  have q : Question V X (V.app Q n) (fun y z => MatchesStems V (Forecast V f z) y) :=
    V.relate (V.app Q n) X (V.env f) (fun e =>
      MatchesStems V (Forecast V (e 2) (e 1)) (e 0)) (by unfold MatchesStems Forecast;sets16410)
  have w := cl.congr (fun z m => table.2 _ mn z (ctx.sub _ m))
  refine (ctx.some (r₃:=MatchesStems V t) q w ?_).congr
    (fun _ k => (table.2 _ mn _ (ctx.sub _ k)).symm) (pt.bc.posted test mq mn).symm
  intro y my
  obtain ⟨S,sub,fin,hy⟩ := (post.2 _ mn).2 y my
  exact ctx.matches win sub fin hy t (fun j m => read j (sub _ m))

end
end IU11121.Spectra.FreshRows
