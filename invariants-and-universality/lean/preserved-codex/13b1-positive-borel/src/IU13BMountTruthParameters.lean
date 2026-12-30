import IU13BMountTruthRead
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

def RowIndex (M : ZFCModel.{0}) (S p : M.obj) :=
  M.ordered S (M.ordered p (M.ordered (num M 2) (M.ordered (num M 4) (num M 5))))

def ReadRows (M : ZFCModel.{0}) : Test M :=
  fun X a i y =>
    ∃ S, M.mem S X ∧ ∃ b, M.mem b X ∧ OrderedIn M X a S b ∧
    ∃ p, M.mem p X ∧ ∃ c, M.mem c X ∧ OrderedIn M X b p c ∧
    ∃ u, M.mem u X ∧ ∃ d, M.mem d X ∧ OrderedIn M X c u d ∧
    ∃ v, M.mem v X ∧ ∃ w, M.mem w X ∧ OrderedIn M X d v w ∧
    ∃ s, M.mem s X ∧ M.mem s S ∧ graphIn M X s u p ∧ graphIn M X s v i ∧ graphIn M X s w y

theorem readRows_adm (M : ZFCModel.{0}) : AdmittedTest M (ReadRows M) := by
  have a := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have b := ordered_test M 1 3 6 (by decide) (by decide) (by decide)
  have c := ordered_test M 6 1 7 (by decide) (by decide) (by decide)
  have d := ordered_test M 7 2 8 (by decide) (by decide) (by decide)
  have u := graphIn_adm_wide M 12 6 1 3 (by decide) (by decide) (by decide)
  have v := graphIn_adm_wide M 12 6 2 4 (by decide) (by decide) (by decide)
  have w := graphIn_adm_wide M 12 6 8 5 (by decide) (by decide) (by decide)
  have r := ((member M 6 0).and (u.and (v.and w))).some 6
  have t := ((d.and r).some 8).some 2
  have m := ((c.and t).some 7).some 1
  have l := ((b.and m).some 6).some 3
  exact ((a.and l).some 1).some 0

theorem FiniteCore.rowIndex (h : FiniteCore M X) (sx : M.mem S X) (px : M.mem p X) :
    M.mem (RowIndex M S p) X ∧ ∀ i y, M.mem i X → M.mem y X →
    (ReadRows M X (RowIndex M S p) i y ↔ ReadsTest M S p i y) := by
  have u := h.trans _ h.nat _ (num_mem M 2)
  have v := h.trans _ h.nat _ (num_mem M 4)
  have w := h.trans _ h.nat _ (num_mem M 5)
  have d := h.ordered v w
  have c := h.ordered u d
  have b := h.ordered px c
  have a := h.ordered sx b
  refine ⟨a,?_⟩
  intro i y ix yx
  constructor
  · rintro ⟨_,m,_,n,o,_,m',_,n',o',_,x,_,z,q,_,f,_,g,r,t,tx,ts,l,l',l''⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans a m n).mp o)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans b m' n').mp o')
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans c x z).mp q)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans d f g).mp r)
    exact ⟨t,ts,(graphIn_iff h.trans tx u px).mp l,
      (graphIn_iff h.trans tx v ix).mp l',(graphIn_iff h.trans tx w yx).mp l''⟩
  rintro ⟨t,ts,l,l',l''⟩
  have tx := h.trans _ sx _ ts
  exact ⟨_,sx,_,b,(ordered_in_iff h.trans a sx b).mpr rfl,
    _,px,_,c,(ordered_in_iff h.trans b px c).mpr rfl,
    _,u,_,d,(ordered_in_iff h.trans c u d).mpr rfl,
    _,v,_,w,(ordered_in_iff h.trans d v w).mpr rfl,
    t,tx,ts,(graphIn_iff h.trans tx u px).mpr l,
    (graphIn_iff h.trans tx v ix).mpr l',(graphIn_iff h.trans tx w yx).mpr l''⟩
end IU13B1.Neeman
