import IU13BMountChart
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

def EdgeCode (M : ZFCModel.{0}) (X F z : M.obj) :=
  ∃ H, M.mem H X ∧ H = F ∧
  ∃ p, M.mem p X ∧ ∃ q, M.mem q X ∧ OrderedIn M X z p q ∧
  ∃ f, M.mem f X ∧ ∃ g, M.mem g X ∧ ∃ a, M.mem a X ∧ ∃ b, M.mem b X ∧
    OrderedIn M X p f a ∧ OrderedIn M X q g b ∧
    ∃ S, M.mem S X ∧ ∃ C, M.mem C X ∧ RankSets.BinaryTestIn M X f g S false ∧
      graphIn M X H S C ∧ graphIn M X C a b

theorem edge_code_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => EdgeCode M X (s 2) (s 4)) := by
  have o := ordered_test M 4 3 5 (by decide) (by decide) (by decide)
  have u := ordered_test M 3 0 6 (by decide) (by decide) (by decide)
  have v := ordered_test M 5 1 7 (by decide) (by decide) (by decide)
  have e := graphIn_adm_wide M 12 8 2 9 (by decide) (by decide) (by decide)
  have c := graphIn_adm_wide M 12 9 6 7 (by decide) (by decide) (by decide)
  have t := (((RankSets.binary_test_in_adm M false).and (e.and c)).some 9).some 2
  have r := ((((u.and (v.and t)).some 7).some 6).some 1).some 0
  exact ((equal M 8 2).and (((o.and r).some 5).some 3)).some 8

theorem components (tx : M.isTrans X) (u : M.mem (M.ordered p q) X) : M.mem p X ∧ M.mem q X := by
  have d := tx _ u (M.pair p q) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨tx _ d _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tx _ d _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem edge_code_iff (h : FiniteCore M Y) (fy : M.mem F Y)
    (py : M.mem p Y) (qy : M.mem q Y) :
    EdgeCode M Y F (M.ordered p q) ↔ ShortExtenderRead M F p q false := by
  have pair : ∀ i j, M.mem i Y → M.mem j Y → M.mem (M.ordered i j) Y := fun _ _ => h.ordered
  constructor
  · rintro ⟨_,_,rfl,_,a,_,b,c,f,u,g,v,x,t,y,w,l,r,S,e,C,d,k,m,z⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans (h.ordered py qy) a b).mp c)
    exact ⟨f,g,x,y,S,C,(ordered_in_iff h.trans a u t).mp l,(ordered_in_iff h.trans b v w).mp r,
      (RankSets.binary_test_in_iff h.trans u v e pair).mp k,
      (graphIn_iff h.trans fy e d).mp m,(graphIn_iff h.trans d t w).mp z⟩
  rintro ⟨f,g,x,y,S,C,rfl,rfl,k,m,z⟩
  obtain ⟨u,t⟩ := components h.trans py
  obtain ⟨v,w⟩ := components h.trans qy
  have e := arg_left h.trans fy m
  have d := edge_mem h.trans fy m
  exact ⟨_,fy,rfl,_,py,_,qy,(ordered_in_iff h.trans (h.ordered py qy) py qy).mpr rfl,
    _,u,_,v,_,t,_,w,(ordered_in_iff h.trans py u t).mpr rfl,(ordered_in_iff h.trans qy v w).mpr rfl,
    _,e,_,d,(RankSets.binary_test_in_iff h.trans u v e pair).mpr k,
    (graphIn_iff h.trans fy e d).mpr m,(graphIn_iff h.trans d t w).mpr z⟩

theorem Local.edges (h : Local M Y) (fy : M.mem F Y) (vy : M.mem V Y) :
    ∃ μ, M.mem μ Y ∧ M.Rel V V μ (fun p q => ShortExtenderRead M F p q false) := by
  obtain ⟨I,iy,k⟩ := h.square vy
  obtain ⟨μ,m,r⟩ := h.sep iy fy (EdgeCode M) (edge_code_adm M)
  refine ⟨μ,m,fun _ a => (k _).mp ((r _).mp a).1,fun p q pv qv => ?_⟩
  have a := (k _).mpr ⟨p,q,pv,qv,rfl⟩
  exact (r _).trans ((and_iff_right a).trans
    (edge_code_iff h.toFiniteCore fy (h.trans _ vy _ pv) (h.trans _ vy _ qv)))
end IU13B1.Neeman
