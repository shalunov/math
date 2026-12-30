import IU13BMountCofinal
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

def IncomingAt (M : ZFCModel.{0}) (Y p t : M.obj) :=
  ∃ μ, M.mem μ Y ∧ ∃ a, M.mem a Y ∧ OrderedIn M Y p μ a ∧
    ∃ I, M.mem I Y ∧ ∃ x, M.mem x Y ∧ OrderedIn M Y a I x ∧
      ∃ z, M.mem z Y ∧ graphIn M Y μ z x ∧ graphIn M Y I z t

theorem incoming_adm (M : ZFCModel.{0}) :
    Adm M (fun Y v => IncomingAt M Y (v 2) (v 4)) := by
  have a := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have b := ordered_test M 1 3 5 (by decide) (by decide) (by decide)
  have c := graphIn_adm M 0 6 5 (by decide) (by decide) (by decide)
  have d := graphIn_adm M 3 6 4 (by decide) (by decide) (by decide)
  exact ((a.and (((b.and ((c.and d).some 6)).some 5).some 3)).some 1).some 0

theorem BoundedRead.collect (h : BoundedRead M V μ G B) (r : M.Rel V J I (Seen M Y μ))
    (y : Local M Y) (my : M.mem μ Y) (iy : M.mem I Y) (vy : M.mem V Y)
    (cy : M.mem C Y) (bd : ∀ i z, M.atPair I i z → M.mem z C) (xv : M.mem x V)
    (done : ∀ z, M.atPair μ z x → M.atPair I z (M.app G z)) :
    M.mem (M.app G x) Y ∧ M.sub (M.app G x) C := by
  have xy := y.trans _ vy _ xv
  have a := y.ordered iy xy
  have p := y.ordered my a
  obtain ⟨U,uy,t⟩ := y.sep cy p (IncomingAt M) (incoming_adm M)
  have sub : M.sub (M.app G x) C := by
    intro b k
    obtain ⟨z,zx,rfl⟩ := (h.law _ xv _).mp k
    exact bd _ _ (done _ zx)
  have e : U = M.app G x := by
    apply M.laws.ext
    intro b
    rw [t,h.law _ xv]
    constructor
    · rintro ⟨bc,_,u,_,v,o,_,s,_,d,o',z,zy,g,f⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff y.trans p u v).mp o)
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff y.trans a s d).mp o')
      have hit := (graphIn_iff y.trans iy zy (y.trans _ cy _ bc)).mp f
      exact ⟨z,(graphIn_iff y.trans my zy xy).mp g,(h.partial_value r hit).2.2⟩
    rintro ⟨z,g,rfl⟩
    have zy := y.trans _ vy _ (h.dom _ _ g)
    have k := done z g
    exact ⟨bd _ _ k,_,my,_,a,(ordered_in_iff y.trans p my a).mpr rfl,
      _,iy,_,xy,(ordered_in_iff y.trans a iy xy).mpr rfl,
      _,zy,(graphIn_iff y.trans my zy xy).mpr g,
      (graphIn_iff y.trans iy zy (edge_mem y.trans iy k)).mpr k⟩
  exact ⟨e ▸ uy,sub⟩
end IU13B1.Neeman
