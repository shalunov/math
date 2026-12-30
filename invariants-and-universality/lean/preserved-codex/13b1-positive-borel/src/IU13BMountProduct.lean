import IU13BMountSeparation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

def PairedIn (M : ZFCModel.{0}) (Z A p : M.obj) :=
  ∃ x, M.mem x Z ∧ M.mem x A ∧ ∃ y, M.mem y Z ∧ M.mem y A ∧ OrderedIn M Z p x y

theorem Local.square (h : Local M X) (ax : M.mem A X) :
    ∃ I, M.mem I X ∧ M.Product A A I := by
  obtain ⟨U,u,l⟩ := h.powers _ ax
  obtain ⟨V,v,r⟩ := h.powers _ u
  have q : Adm M (fun Z s => PairedIn M Z (s 2) (s 4)) :=
    (((member M 0 2).and (((member M 1 2).and
      (ordered_test M 4 0 1 (by decide) (by decide) (by decide))).some 1)).some 0)
  obtain ⟨I,t,g⟩ := h.sep v ax (PairedIn M) q
  have mem x y (a : M.mem x A) (b : M.mem y A) : M.mem (M.pair x y) U := by
    apply (l _ (h.pair (h.trans _ ax _ a) (h.trans _ ax _ b))).mpr
    intro z e
    rcases (M.laws.pair_spec _ _ _).mp e with rfl|rfl
    · exact a
    exact b
  refine ⟨I,t,fun z => ?_⟩
  rw [g]
  constructor
  · rintro ⟨zv,x,xx,xa,y,yx,ya,o⟩
    exact ⟨x,y,xa,ya,(ordered_in_iff h.trans (h.trans _ v _ zv) xx yx).mp o⟩
  rintro ⟨x,y,xa,ya,rfl⟩
  have xx := h.trans _ ax _ xa
  have yx := h.trans _ ax _ ya
  have z := h.ordered xx yx
  refine ⟨(r _ z).mpr ?_,x,xx,xa,y,yx,ya,(ordered_in_iff h.trans z xx yx).mpr rfl⟩
  intro i a
  rcases (M.laws.pair_spec _ _ _).mp a with rfl|rfl
  · exact mem _ _ xa xa
  exact mem _ _ xa ya
end IU13B1.Neeman
