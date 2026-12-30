import RelayScalarTwoSourceAcceptanceNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

theorem domain_mem_of_graph_in_transitive {X f x y : M.obj}
    (tr : M.isTrans X) (fx : M.mem f X) (xy : M.atPair f x y) : M.mem x X := by
  have pair := tr _ fx _ xy
  have a := tr _ pair _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact tr _ a _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))

def RelativeTranspose (M : ZFCModel.{0}) (X S W : M.obj) :=
  ∀ d u, M.mem d X → M.mem u X → graphIn M X W d u →
    ∀ i x, M.mem i X → M.mem x X →
      (graphIn M X u i x ↔ ∃ f, M.mem f X ∧ graphIn M X S i f ∧ graphIn M X f d x)

private theorem relative_transpose_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => RelativeTranspose M X (q 0) (q 1)) := by
  have du := graphIn_adm_wide M 16 1 3 4 (by decide) (by decide) (by decide)
  have ix := graphIn_adm_wide M 16 4 5 6 (by decide) (by decide) (by decide)
  have sf := graphIn_adm_wide M 16 0 5 7 (by decide) (by decide) (by decide)
  have fx := graphIn_adm_wide M 16 7 3 6 (by decide) (by decide) (by decide)
  have test := (ix.iff ((sf.and fx).some 7)).all 6 |>.all 5
  refine ((du.imp test).all 4 |>.all 3).congr ?_
  intro X s
  simp (disch := decide) only [RelativeTranspose,Function.update_self,Function.update_of_ne]
  constructor
  · intro h d u dx ux du i x hi hx
    exact h _ dx _ ux du _ hi _ hx
  · intro h d dx u ux du i hi x hx
    exact h _ _ dx ux du _ _ hi hx

theorem relative_transpose_iff {X S W : M.obj} (tr : M.isTrans X)
    (sx : M.mem S X) (wx : M.mem W X) :
    RelativeTranspose M X S W ↔ ∀ d u, M.atPair W d u → SeedTupleRead M S d u := by
  constructor
  · intro h d u du i x
    have dx := domain_mem_of_graph_in_transitive tr wx du
    have ux := Emb.edge_mem tr wx du
    have rd := h _ _ dx ux ((graphIn_iff tr wx dx ux).mpr du)
    constructor
    · intro ix
      have ii := domain_mem_of_graph_in_transitive tr ux ix
      have xx := Emb.edge_mem tr ux ix
      obtain ⟨f,fx,ifi,df⟩ := (rd _ _ ii xx).mp ((graphIn_iff tr ux ii xx).mpr ix)
      exact ⟨_,(graphIn_iff tr sx ii fx).mp ifi,(graphIn_iff tr fx dx xx).mp df⟩
    · rintro ⟨f,ifi,df⟩
      have ii := domain_mem_of_graph_in_transitive tr sx ifi
      have fx := Emb.edge_mem tr sx ifi
      have xx := Emb.edge_mem tr fx df
      exact (graphIn_iff tr ux ii xx).mp ((rd _ _ ii xx).mpr
        ⟨f,fx,(graphIn_iff tr sx ii fx).mpr ifi,(graphIn_iff tr fx dx xx).mpr df⟩)
  · intro h d u dx ux du i x ii xx
    have rd := h _ _ ((graphIn_iff tr wx dx ux).mp du) i x
    constructor
    · intro ix
      obtain ⟨f,ifi,df⟩ := rd.mp ((graphIn_iff tr ux ii xx).mp ix)
      have fx := Emb.edge_mem tr sx ifi
      exact ⟨f,fx,(graphIn_iff tr sx ii fx).mpr ifi,(graphIn_iff tr fx dx xx).mpr df⟩
    · rintro ⟨f,fx,ifi,df⟩
      exact (graphIn_iff tr ux ii xx).mpr (rd.mpr
        ⟨f,(graphIn_iff tr sx ii fx).mp ifi,(graphIn_iff tr fx dx xx).mp df⟩)

theorem original_elementary_transposes_actual_seed_tuple {X Y p S W : M.obj}
    (e : Elementary M X Y p) (xt : M.isTrans X) (yt : M.isTrans Y)
    (sx : M.mem S X) (wx : M.mem W X)
    (trans : ∀ d u, M.atPair W d u → SeedTupleRead M S d u) :
    ∀ d u, M.atPair (M.app p W) d u → SeedTupleRead M (M.app p S) d u := by
  have src := (relative_transpose_iff xt sx wx).mpr trans
  have h := (e.transfer3 (relative_transpose_adm M) sx wx wx).mp src
  exact (relative_transpose_iff yt (e.1.2 _ sx).1 (e.1.2 _ wx).1).mp h

end IU13B2.Dyadic.InternalTree.Loom.RankSets
