import IU13BMountCarrier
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

def BoundedRow (M : ZFCModel.{0}) (X κ L ρ E z : M.obj) :=
  ∃ f, M.mem f X ∧ ∃ a, M.mem a X ∧ M.mem a ρ ∧ OrderedIn M X z f a ∧
    ∃ D, M.mem D X ∧ (∀ i, M.mem i X → M.mem i D → M.mem i κ) ∧
      MapInRank M X D L f ∧ ∃ B, M.mem B X ∧ graphIn M X E D B ∧ M.mem a B

def PackedRow (M : ZFCModel.{0}) (X p z : M.obj) :=
  ∃ r, M.mem r X ∧ ∃ s, M.mem s X ∧ OrderedIn M X p r s ∧
    ∃ κ, M.mem κ X ∧ ∃ L, M.mem L X ∧ OrderedIn M X r κ L ∧
    ∃ ρ, M.mem ρ X ∧ ∃ E, M.mem E X ∧ OrderedIn M X s ρ E ∧ BoundedRow M X κ L ρ E z

theorem packed_adm (M : ZFCModel.{0}) :
    Adm M (fun X v => PackedRow M X (v 2) (v 4)) := by
  have t := graphIn_adm_wide M 14 7 10 11 (by decide) (by decide) (by decide)
  have f := adm_map_high M 10 5 8 (by decide) (by decide) (by decide)
  have u := ordered_test M 4 8 1 (by decide) (by decide) (by decide)
  have p := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have l := ordered_test M 0 3 5 (by decide) (by decide) (by decide)
  have e := ordered_test M 1 6 7 (by decide) (by decide) (by decide)
  have d := ((member M 12 10).imp (member M 12 3)).all 12
  have b := (d.and (f.and ((t.and (member M 1 11)).some 11))).some 10
  have a := (((member M 1 6).and (u.and b)).some 1).some 8
  exact ((p.and ((l.and ((e.and a).some 7 |>.some 6)).some 5 |>.some 3)).some 1).some 0

def packet (M : ZFCModel.{0}) (κ L ρ E : M.obj) :=
  M.ordered (M.ordered κ L) (M.ordered ρ E)

theorem packed_iff {z : M.obj} (h : FiniteCore M Y) (ky : M.mem κ Y) (ly : M.mem L Y)
    (ry : M.mem ρ Y) (ey : M.mem E Y) (zy : M.mem z Y) :
    PackedRow M Y (packet M κ L ρ E) z ↔ ShortRepresentative M κ L Y E ρ z := by
  have r := h.ordered ky ly
  have s := h.ordered ry ey
  have v := h.ordered r s
  constructor
  · rintro ⟨_,p,_,q,d,_,a,_,b,c,_,k,_,m,i,f,fy,g,gy,gr,t,D,dy,sub,u,B,by',o,l⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans v p q).mp d)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans p a b).mp c)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans q k m).mp i)
    exact ⟨f,g,D,B,fy,gr,⟨fun _ j => sub _ (h.trans _ dy _ j) j,
      LevyGraph.of_map ((mapInRank_iff h.trans dy b fy).mp u)⟩,
      (graphIn_iff h.trans m dy by').mp o,l,(ordered_in_iff h.trans zy fy gy).mp t⟩
  rintro ⟨f,g,D,B,fy,gr,u,t,l,rfl⟩
  have gy := h.trans _ ry _ gr
  have dy := arg_left h.trans ey t
  have by' := edge_mem h.trans ey t
  exact ⟨_,r,_,s,(ordered_in_iff h.trans v r s).mpr rfl,_,ky,_,ly,
    (ordered_in_iff h.trans r ky ly).mpr rfl,_,ry,_,ey,(ordered_in_iff h.trans s ry ey).mpr rfl,
    f,fy,g,gy,gr,(ordered_in_iff h.trans zy fy gy).mpr rfl,D,dy,fun _ _ => u.1 _,
    (mapInRank_iff h.trans dy ly fy).mpr u.2.map,B,by',(graphIn_iff h.trans ey dy by').mpr t,l⟩
end IU13B1.Neeman
