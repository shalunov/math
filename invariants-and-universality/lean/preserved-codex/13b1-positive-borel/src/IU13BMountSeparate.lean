import IU13BMountElementary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

theorem Witnesses.separate (w : Witnesses M P H) (b : M.sub H P) (p : M.isTrans P)
    (x y : M.obj) (xh : M.mem x H) (yh : M.mem y H)
    (d : ∃ z, M.mem z x ∧ ¬M.mem z y) :
    ∃ z, M.mem z H ∧ M.mem z x ∧ ¬M.mem z y := by
  have a := num_lt M (show 0 < 3 by decide)
  have l := num_lt M (show 1 < 3 by decide)
  have u := num_lt M (show 2 < 3 by decide)
  obtain ⟨V,v⟩ := M.map_space (num M 3) P
  obtain ⟨D,r⟩ := atom_set v u a False
  obtain ⟨E,k⟩ := atom_set v u l False
  obtain ⟨F,f⟩ := Emb.difference M V E
  obtain ⟨R,q⟩ := Emb.intersection M D F
  have g : ∀ K, Closed M (num M 3) P P V V K → M.atPair K R R := by
    intro K h
    have e := h.atoms _ _ u l E E (.inr ⟨k,k⟩)
    exact h.conj _ _ _ _ (h.atoms _ _ u a D D (.inr ⟨r,r⟩)) (h.neg _ _ e _ _ f f) _ _ q q
  obtain ⟨s,m,fit,_⟩ := Emb.triple (num M 3) xh yh xh
  have mp : M.Map s (num M 3) P :=
    ⟨m.1,fun _ i => ⟨b _ (m.2 _ i).1,(m.2 _ i).2⟩⟩
  have eval (t) (c : column M (num M 3) P s t (num M 2)) :
      M.mem t R ↔ M.mem (M.app t (num M 2)) x ∧ ¬M.mem (M.app t (num M 2)) y := by
    have tx : M.app t (num M 0) = x :=
      (c.2.2 _ a (num_ne M (show 0 ≠ 2 by decide))).symm.trans (fit 0 a)
    have ty : M.app t (num M 1) = y :=
      (c.2.2 _ l (num_ne M (show 1 ≠ 2 by decide))).symm.trans (fit 1 l)
    rw [q,r,f,k,tx,ty]
    simp only [(v _).mpr c.2.1,true_and,false_and,false_or,not_false_eq_true]
  obtain ⟨z,zx,zy⟩ := d
  obtain ⟨t,mt,off,at2⟩ := change_at (a := num M 2) mp (p _ (b _ xh) _ zx)
  have col : column M (num M 3) P s t (num M 2) := ⟨mp,mt,off⟩
  have tr := (eval t col).mpr (by rw [at2 u];exact ⟨zx,zy⟩)
  obtain ⟨t',r',c',h'⟩ := w _ (num_mem M 3) _ v _ g _ u _ m ⟨t,tr,col⟩
  exact ⟨_,h',(eval _ c').mp r'⟩
end IU13B1.Neeman
