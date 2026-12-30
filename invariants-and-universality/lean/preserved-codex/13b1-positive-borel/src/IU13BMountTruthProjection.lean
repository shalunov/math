import IU13BMountTruthAtom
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

def VaryAt (M : ZFCModel.{0}) (X p s : M.obj) :=
  ∃ D, M.mem D X ∧ ∃ i, M.mem i X ∧ OrderedIn M X p D i ∧
    ∃ t, M.mem t X ∧ M.mem t D ∧ ∀ j, M.mem j X → j ≠ i →
      ∀ y, M.mem y X → graphIn M X s j y → graphIn M X t j y

theorem varyAt_adm (M : ZFCModel.{0}) :
    Adm M (fun X v => VaryAt M X (v 2) (v 4)) := by
  have p := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have u := graphIn_adm M 4 5 6 (by decide) (by decide) (by decide)
  have v := graphIn_adm M 3 5 6 (by decide) (by decide) (by decide)
  have a := (((equal M 5 1).neg).imp ((u.imp v).all 6)).all 5
  exact ((p.and (((member M 3 0).and a).some 3)).some 1).some 0

theorem Local.projection_mem (h : Local M X) (nx : M.mem n X) (ax : M.mem A X)
    (ux : M.mem U X) (c : codes M n A U) (hi : M.mem i n)
    (dx : M.mem D X) (du : M.sub D U) (d : project M n A D i E) :
    M.mem E X ∧ M.sub E U := by
  have ix := h.trans _ nx _ hi
  have r := h.ordered dx ix
  obtain ⟨C,cx,q⟩ := h.sep ux r (VaryAt M) (varyAt_adm _)
  have ce : C = E := by
    apply M.laws.ext
    intro s
    rw [q,d]
    constructor
    · rintro ⟨su,_,a,_,b,u,t,tx,td,w⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans r a b).mp u)
      have m := (c _).mp su
      have mt := (c _).mp (du _ td)
      refine ⟨t,td,m,mt,?_⟩
      intro j jn ne
      have jx := h.trans _ nx _ jn
      have yx := h.trans _ ax _ (m.2 _ jn).1
      exact (map_at mt ((graphIn_iff h.trans tx jx yx).mp
        (w j jx ne _ yx ((graphIn_iff h.trans (h.trans _ ux _ su) jx yx).mpr (m.2 _ jn).2)))).symm
    rintro ⟨t,td,m,mt,w⟩
    have su := (c _).mpr m
    have tx := h.trans _ dx _ td
    refine ⟨su,_,dx,_,ix,(ordered_in_iff h.trans r dx ix).mpr rfl,t,tx,td,?_⟩
    intro j jx ne y yx g
    have a := (graphIn_iff h.trans (h.trans _ ux _ su) jx yx).mp g
    have jn := (pair_domain m a).1
    have e := (w j jn ne).symm.trans (map_at m a)
    exact (graphIn_iff h.trans tx jx yx).mpr (e ▸ (mt.2 _ jn).2)
  refine ⟨ce ▸ cx,fun s se => ?_⟩
  obtain ⟨_,_,m,_⟩ := (d _).mp se
  exact (c _).mpr m
end IU13B1.Neeman
