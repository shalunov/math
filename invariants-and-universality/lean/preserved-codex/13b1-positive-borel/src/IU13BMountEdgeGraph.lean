import IU13BMountCollapse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

def RowEdge (M : ZFCModel.{0}) (P f z : M.obj) :=
  ∃ i, M.mem i P ∧ ∃ j, M.mem j P ∧ OrderedIn M P z i j ∧
    ∃ x, M.mem x P ∧ ∃ y, M.mem y P ∧ graphIn M P f i x ∧ graphIn M P f j y ∧ M.mem x y

theorem rowEdge_adm (M : ZFCModel.{0}) :
    Adm M (fun X v => RowEdge M X (v 2) (v 4)) := by
  have p := ordered_test M 4 0 1 (by decide) (by decide) (by decide)
  have a := graphIn_adm M 2 0 3 (by decide) (by decide) (by decide)
  have b := graphIn_adm M 2 1 5 (by decide) (by decide) (by decide)
  exact ((p.and (((a.and (b.and (member M 3 5))).some 5).some 3)).some 1).some 0

theorem Local.pullback {f : M.obj} (h : Local M P) (v : M.mem V P) (fp : M.mem f P)
    (m : M.Map f V B) :
    ∃ μ, M.mem μ P ∧ PairSet M V μ ∧
      M.Rel V V μ (fun i j => M.mem (M.app f i) (M.app f j)) := by
  obtain ⟨I,ip,w⟩ := h.square v
  obtain ⟨μ,mp,l⟩ := h.sep ip fp (RowEdge M) (rowEdge_adm _)
  have ps : PairSet M V μ := fun _ u => (w _).mp ((l _).mp u).1
  refine ⟨μ,mp,ps,ps,?_⟩
  intro i j a b
  have x := h.trans _ v _ a
  have y := h.trans _ v _ b
  have k := h.ordered x y
  have p := edge_mem h.trans fp (m.2 _ a).2
  have q := edge_mem h.trans fp (m.2 _ b).2
  constructor
  · intro e
    obtain ⟨_,_,u,_,d,t,_,r,_,s,g,c,z⟩ := (l _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans k u d).mp t)
    rw [map_at m ((graphIn_iff h.trans fp x r).mp g),map_at m ((graphIn_iff h.trans fp y s).mp c)]
    exact z
  intro d
  exact (l _).mpr ⟨(w _).mpr ⟨i,j,a,b,rfl⟩,_,x,_,y,(ordered_in_iff h.trans k x y).mpr rfl,
    _,p,_,q,(graphIn_iff h.trans fp x p).mpr (m.2 _ a).2,
    (graphIn_iff h.trans fp y q).mpr (m.2 _ b).2,d⟩
end IU13B1.Neeman
