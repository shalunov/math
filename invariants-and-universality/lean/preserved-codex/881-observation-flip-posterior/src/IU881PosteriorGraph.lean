import IU881FlipPosterior
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def posteriorRow (n a : N M) (z : Real M) := wordGraph M (fun j => flipPosterior d n a j z)
def posteriorBook (n : N M) (z : Real M) := wordGraph M (fun a => posteriorRow d n a z)
def posteriorGraph (n : N M) := graphOn M (IU882.C M) (fun t => posteriorBook d n (view M t))

theorem posteriorRowV (n : N M) (h : Num A i) (v : RV A y) :
    V A (fun t => posteriorRow d n (i t) (y t)) :=
  vgraph (V.const _) (flipPosteriorV d n h.up (Num.norm (V.last _)) v.up)

theorem posteriorBookV (n : N M) (v : RV A y) :
    V A (fun t => posteriorBook d n (y t)) :=
  vgraph (V.const _) (posteriorRowV d n (Num.norm (V.last _)) v.up)

theorem posterior_row (ad : AD M) (n a : N M) (z : Real M) :
    wordTable M (NumberCuts M) (fun j => flipPosterior d n a j z) :=
  word_table (flipPosteriorV d n (Num.const _) (Num.norm (V.root M)) (RV.const z))
    (fun j => (posterior_unit d ad n a j).r.cut z)

theorem posterior_book (ad : AD M) (n : N M) (z : Real M) :
    wordTable M (wordRows M (NumberCuts M)) (fun a => posteriorRow d n a z) :=
  word_table (posteriorRowV d n (Num.norm (V.root M)) (RV.const z))
    (fun a => row_in (posterior_row d ad n a z).1)

theorem posterior_graph (ad : AD M) (n : N M) :
    Maps M (IU882.C M) (wordRows M (wordRows M (NumberCuts M))) (posteriorGraph d n) ∧
    ∀ (z : Real M) (a : N M),
      read M (read M (posteriorGraph d n) z.v) a.v = posteriorRow d n a z ∧
      ∀ j : N M, read M (read M (read M (posteriorGraph d n) z.v) a.v) j.v =
        flipPosterior d n a j z := by
  have v := posteriorBookV d n (RV.view (V.root M))
  refine ⟨maps_graph v (fun _ _ => row_in (posterior_book d ad n _).1),fun z a => ?_⟩
  have k : M.mem z.v (IU882.C M) := (M.power_spec _ _).mpr z.sub
  rw [posteriorGraph,rd_graph v k,view_eq,posteriorBook,(posterior_book d ad n z).2]
  exact ⟨rfl,(posterior_row d ad n a z).2⟩

/-- A single bank of strict tests, indexed by the model pair
(history, (program, rational code)). -/
def posteriorTest (n a j : N M) (q : QPos M) :=
  tapeSet M (fun z => cutHas (flipPosterior d n a j z) q)

def posteriorTests (n : N M) :=
  wordGraph M (fun t => posteriorTest d n (lo t) (lo (hi t)) (qRead M (hi (hi t)).v))

theorem posterior_tests (ad : AD M) (n : N M) :
    Maps M M.omega (ActualBorel M) (posteriorTests d n) ∧
    ∀ (a j : N M) (q : QPos M) (z : Real M),
      M.mem z.v (read M (posteriorTests d n) (cp a (cp j (cp q.num q.den))).v) ↔
        cutHas (flipPosterior d n a j z) q := by
  have i := Num.norm (V.root M)
  have t : wordTable M (ActualBorel M)
      (fun t => posteriorTest d n (lo t) (lo (hi t)) (qRead M (hi (hi t)).v)) :=
    word_table (vcut (V.const _) ((qReadV i.hi.hi.v).up.mem
      (flipPosteriorV d n i.lo.up i.hi.lo.up (RV.view (V.last _)))))
      (fun _ => (posterior_unit d ad n _ _).r.test _)
  refine ⟨t.1,fun a j q z => ?_⟩
  simp only [posteriorTests,t.2,lo_cp,hi_cp]
  change M.mem z.v (posteriorTest d n a j (qRead M (qCode q))) ↔ _
  rw [qRead_code]
  exact tapeSet_real ((posterior_unit d ad n a j).r.has q).code z

end IU881.Freeze
