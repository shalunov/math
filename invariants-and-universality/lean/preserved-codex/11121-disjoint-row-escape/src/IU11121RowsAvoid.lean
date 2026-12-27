import IU11121RowsSupport
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

theorem omitted_avoid
    (P : Data V R.bits R.space R.events c f R.ν)
    (sp : Subproduct R R' p) (codes : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Y)
    {T' : W'.obj} (sub : W'.sub T' (R'.old Y))
    (mA : V.Map A V.omega X) (mr : V.Map r V.omega R.events)
    (hA : ∀ j, V.mem j V.omega → V.Map (V.app A j) V.omega R.events)
    (outside : ¬ V.mem a l)
    (control : ∀ t, Row V R.bits a t → ∀ j, V.mem j V.omega →
      Controls V R.space (V.app r j) t ∧ ∀ i, V.mem i V.omega →
      Controls V R.space (V.app (V.app A j) i) t)
    (small : ∀ z, ∃ j, V.mem j V.omega ∧ ¬ V.mem z (V.app R.ν (V.app r j)))
    (safe : ∀ j u, V.mem j V.omega → FiniteSubset V.toSets u V.omega →
      (∀ i, V.mem i u → W'.mem (R'.old (V.ordered j i)) T') →
      ∀ d, Cup V u (V.app A j) d → V.sub (V.app R.ν d) (V.app R.ν (V.app r j))) :
    ∃ j, V.mem j V.omega ∧ ∀ i, V.mem i V.omega →
      W'.mem (R'.old (V.ordered j i)) T' →
      ¬ W.mem (R.old (V.app (V.app A j) i)) R.G := by
  obtain ⟨L,hL,ls⟩ := list_prefix V
  obtain ⟨q,F,mq,oq,mf,ev⟩ := bank_input codes sq sub
  obtain ⟨t,rt⟩ := row V R.bits a
  have st : V.sub t R.bits := fun z m => ((rt z).mp m).1
  have es : V.sub V.empty R.bits := fun z m => (V.laws.empty_spec _ m).elim
  obtain ⟨Z,hZ,order⟩ := independent P sp es (controls_space V _ _) st
    (fun z m => (V.laws.empty_spec _ m).elim) (row_outside (R' := R') (R := R) outside rt)
  refine projection_avoid (R := R) (S' := R') (mono_data P) (plus_data V) hL sq
    sp.2.2.2.1 (fun d u hd pre => (sp.2.2.2.2.2 _ _ hd pre).2)
    mq oq mf ev mA mr hA small (fun j hj => (hZ _).mpr ⟨(mr.2 _ hj).1,(control _ rt j hj).1⟩)
    ?_ order (fun j u hj hu => safe j u hj ((ls _).mp hu))
  exact fun j u d hj hu cu => (hZ d).mpr
    (supported_cup P (hA _ hj) (control _ rt _ hj).2 (hL.inside u hu) cu)

end
end IU11121.Spectra.FreshRows
