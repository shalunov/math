import IU13BMountJoin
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

def AtomAt (M : ZFCModel.{0}) (b : Prop) (X p s : M.obj) :=
  ∃ i, M.mem i X ∧ ∃ j, M.mem j X ∧ OrderedIn M X p i j ∧
    ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ graphIn M X s i x ∧ graphIn M X s j y ∧
      ((b ∧ x = y) ∨ (¬b ∧ M.mem x y))

theorem atomAt_adm (M : ZFCModel.{0}) (b : Prop) :
    Adm M (fun X v => AtomAt M b X (v 2) (v 4)) := by
  have p := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have r := graphIn_adm M 4 0 3 (by decide) (by decide) (by decide)
  have q := graphIn_adm M 4 1 5 (by decide) (by decide) (by decide)
  have u : Adm M (fun _ v => (b ∧ v 3 = v 5) ∨ (¬b ∧ M.mem (v 3) (v 5))) := by
    by_cases k : b
    · simpa only [k, true_and,not_true_eq_false,false_and,or_false] using equal M 3 5
    simpa only [k,false_and,not_false_eq_true,true_and,false_or] using member M 3 5
  exact ((p.and (((r.and (q.and u)).some 5).some 3)).some 1).some 0

theorem Local.atom_mem (h : Local M X) (nx : M.mem n X) (ax : M.mem A X)
    (ux : M.mem U X) (c : codes M n A U) (hi : M.mem i n) (hj : M.mem j n)
    {b : Prop} (d : atom M U D i j b) : M.mem D X ∧ M.sub D U := by
  have ix := h.trans _ nx _ hi
  have jx := h.trans _ nx _ hj
  have r := h.ordered ix jx
  obtain ⟨C,cx,q⟩ := h.sep ux r (AtomAt M b) (atomAt_adm _ _)
  have cd : C = D := by
    apply M.laws.ext
    intro s
    rw [q,d]
    refine and_congr_right fun su => ?_
    have sx := h.trans _ ux _ su
    have m := (c _).mp su
    constructor
    · rintro ⟨_,u,_,v,t,x,hx,y,hy,a,b,z⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans r u v).mp t)
      rwa [map_at m ((graphIn_iff h.trans sx ix hx).mp a),
        map_at m ((graphIn_iff h.trans sx jx hy).mp b)]
    have a := m.2 _ hi
    have b' := m.2 _ hj
    exact fun v => ⟨_,ix,_,jx,(ordered_in_iff h.trans r ix jx).mpr rfl,
      _,h.trans _ ax _ a.1,_,h.trans _ ax _ b'.1,
      (graphIn_iff h.trans sx ix (h.trans _ ax _ a.1)).mpr a.2,
      (graphIn_iff h.trans sx jx (h.trans _ ax _ b'.1)).mpr b'.2,v⟩
  exact ⟨cd ▸ cx,fun _ a => ((d _).mp a).1⟩
end IU13B1.Neeman
