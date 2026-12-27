import IU11121RowsAvoid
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

theorem block_escapes
    (P : Data V R.bits R.space R.events c f R.ν)
    (sp : Subproduct R R' p) (codes : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Y)
    {T' : W'.obj} (sub : W'.sub T' (R'.old Y))
    (big : ¬ FiniteSet V J) (inside : V.sub J k)
    (outside : ∀ j, V.mem j J → ¬ V.mem j l)
    (mA : V.Map A J X) (mr : V.Map r J R.events)
    (hA : ∀ j, V.mem j J → V.Map (V.app A j) V.omega R.events)
    (control : ∀ j, V.mem j J → ∀ t, Row V R.bits j t →
      Controls V R.space (V.app r j) t ∧ ∀ i, V.mem i V.omega →
      Controls V R.space (V.app (V.app A j) i) t)
    (ha : 0 < α) (gap : α < β)
    (small : ∀ j, V.mem j J → ¬ V.mem (frac α β) (V.app R.ν (V.app r j)))
    (safe : ∀ j u, V.mem j J → FiniteSubset V.toSets u V.omega →
      (∀ i, V.mem i u → W'.mem (R'.old (V.ordered V.empty i)) T') →
      ∀ d, Cup V u (V.app A j) d → V.sub (V.app R.ν d) (V.app R.ν (V.app r j))) :
    ∃ j, V.mem j J ∧ ∀ i, V.mem i V.omega →
      W'.mem (R'.old (V.ordered V.empty i)) T' →
      ¬ W.mem (R.old (V.app (V.app A j) i)) R.G := by
  obtain ⟨L,hL,ls⟩ := list_prefix V
  obtain ⟨q,F,mq,oq,mf,ev⟩ := bank_input codes sq sub
  refine projection_block (R := R) (S' := R') (mono_data P) (plus_data V) hL sq
    sp.2.2.2.1 (fun d u hd pre => (sp.2.2.2.2.2 _ _ hd pre).2)
    mq oq mf ev mA mr hA ?_ (fun j u hj hu => safe j u hj ((ls _).mp hu))
  intro d hd
  obtain ⟨B,s,hb,fs,cb,rate⟩ := positive_local P hd ha gap
  obtain ⟨j,hj,away⟩ := row_escape (R := R) big inside fs
  obtain ⟨t,rt⟩ := row V R.bits j
  have st : V.sub t R.bits := fun z m => ((rt z).mp m).1
  have sep := away t rt
  obtain ⟨Z,hZ,order⟩ := independent P sp fs.1 cb st sep
    (row_outside (R' := R') (R := R) (outside j hj) rt)
  have hr := (mr.2 _ hj).1
  obtain ⟨cr,ca⟩ := control j hj t rt
  refine ⟨j,B,Z,hj,hb,(hZ _).mpr ⟨hr,cr⟩,
    fun u a hu cu => (hZ a).mpr (supported_cup P (hA _ hj) ca (hL.inside u hu) cu),?_,order⟩
  obtain ⟨u,cu⟩ := intersection V.laws B (V.app r j)
  obtain ⟨v,cv⟩ := intersection V.laws B d
  have prod := (support_law P hb hr fs.1 st sep cb cr cu).2
  exact fun cmp => rate _ _ (small j hj) prod v cv
    ((compare_iff P.probability hb hd.1 hr cv cu).mp cmp)

end
end IU11121.Spectra.FreshRows
