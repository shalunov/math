import IU881BlockBayes
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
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
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

def rowGraph (J : N M → N M → Real M → M.obj) :=
  graphOn M (IU882.C M) (fun r => wordGraph M (fun i => J (lo i) (hi i) (view M r)))

def strictGraph (J : N M → N M → Real M → M.obj) :=
  wordGraph M (fun i => tapeSet M (fun z => cutHas (J (lo i) (lo (hi i)) z) (qRead M (hi (hi i)).v)))

def tables (J : N M → N M → Real M → M.obj) :=
  Maps M (IU882.C M) (wordRows M (NumberCuts M)) (rowGraph J) ∧
  Maps M M.omega (ActualBorel M) (strictGraph J) ∧
  ∀ (a c : N M) (z : Real M),
    read M (read M (rowGraph J) z.v) (cp a c).v = J a c z ∧
    ∀ q : QPos M, M.mem z.v (read M (strictGraph J) (cp a (cp c (cp q.num q.den))).v) ↔
      cutHas (J a c z) q

theorem tables_of {J : N M → N M → Real M → M.obj}
    (u : ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M},
      Num A i → Num A j → RV A y → V A (fun t => J (i t) (j t) (y t)))
    (r : ∀ a c, CutRails M (J a c)) : tables J := by
  have idx := Num.norm (V.root M)
  have s (z : Real M) : wordTable M (NumberCuts M) (fun i => J (lo i) (hi i) z) :=
    word_table (u idx.lo idx.hi (RV.const z)) (fun _ => (r _ _).cut z)
  have v : V (base M) (fun t => wordGraph M (fun i => J (lo i) (hi i) (view M t))) := by
    have i := Num.norm (V.last (base M))
    exact vgraph (V.const _) (u i.lo i.hi (RV.view (V.root M).up))
  have t : wordTable M (ActualBorel M)
      (fun i => tapeSet M (fun z => cutHas (J (lo i) (lo (hi i)) z) (qRead M (hi (hi i)).v))) :=
    word_table (vcut (V.const _) ((qReadV idx.hi.hi.v).up.mem
      (u idx.lo.up idx.hi.lo.up (RV.view (V.last _))))) (fun _ => (r _ _).test _)
  refine ⟨maps_graph v (fun _ _ => row_in (s _).1),t.1,fun a c z => ⟨?_,?_⟩⟩
  · have k : M.mem z.v (IU882.C M) := (M.power_spec _ _).mpr z.sub
    rw [rowGraph,rd_graph v k,view_eq,(s z).2]
    simp only [lo_cp,hi_cp]
  intro q
  rw [strictGraph,t.2]
  simp only [lo_cp,hi_cp]
  change M.mem z.v (tapeSet M (fun x => cutHas (J a c x) (qRead M (qCode q)))) ↔ _
  rw [qRead_code,tapeSet_real ((r a c).has q).code]

theorem law_tables (ad : AD M) (e : M.mem X (ActualBorel M)) (m : Nat) :
    tables (law d X m) := by
  apply tables_of (fun i j v => lawV d m (V.const _) i j v)
  intro a c
  have p := (mass_unit d ad e a).r
  exact CutRails.branch (p.eq (fixedRails (numerical_zero M))) (fixedRails (mesh_mem _))
    (p.quot (mass_unit d ad e c).r)

theorem post_tables (ad : AD M) (e : M.mem X (ActualBorel M)) (j : N M) :
    tables (fun _ c => post d X j c) :=
  tables_of (fun _ i v => postV d (V.const _) (Num.const _) i v) (fun _ c => (post_unit d ad e j c).r)

end IU881.Freeze.Block
