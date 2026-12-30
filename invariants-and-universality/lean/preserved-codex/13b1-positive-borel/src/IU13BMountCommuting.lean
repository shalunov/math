import IU13BMountShapes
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

def Commutes (M : ZFCModel.{0}) (p : Shape) (κ Λ H D : M.obj) :=
  ∀ S C U V, M.atPair D S C → M.atPair D U V →
    Lift3 M κ Λ H (p.test M S U) (p.test M C V)

def InternalCommutes (M : ZFCModel.{0}) (p : Shape) (X κ Λ H D : M.obj) :=
  ∀ S, M.mem S X → ∀ C, M.mem C X → ∀ U, M.mem U X → ∀ V, M.mem V X →
    graphIn M X D S C → graphIn M X D U V →
    ∃ A, M.mem A X ∧ ∃ B, M.mem B X ∧ graphIn M X H A B ∧
      Displays M p X κ A S U ∧ Displays M p X Λ B C V

theorem commute_iff {p : Shape} (h : FiniteCore M X) (kx : M.mem κ X)
    (lx : M.mem Λ X) (hx : M.mem H X) (dx : M.mem D X) :
    InternalCommutes M p X κ Λ H D ↔ Commutes M p κ Λ H D := by
  constructor
  · intro r S C U V a b
    have sx := arg_left h.trans dx a
    have cx := edge_mem h.trans dx a
    have ux := arg_left h.trans dx b
    have vx := edge_mem h.trans dx b
    obtain ⟨A,ax,B,bx,g,i,j⟩ := r _ sx _ cx _ ux _ vx
      ((graphIn_iff h.trans dx sx cx).mpr a) ((graphIn_iff h.trans dx ux vx).mpr b)
    exact ⟨A,B,(graphIn_iff h.trans hx ax bx).mp g,
      (displays_iff h kx ax sx ux).mp i,(displays_iff h lx bx cx vx).mp j⟩
  intro r S sx C cx U ux V vx a b
  obtain ⟨A,B,g,i,j⟩ := r _ _ _ _
    ((graphIn_iff h.trans dx sx cx).mp a) ((graphIn_iff h.trans dx ux vx).mp b)
  have ax := arg_left h.trans hx g
  have bx := edge_mem h.trans hx g
  exact ⟨_,ax,_,bx,(graphIn_iff h.trans hx ax bx).mpr g,
    (displays_iff h kx ax sx ux).mpr i,(displays_iff h lx bx cx vx).mpr j⟩

theorem commute_adm (M : ZFCModel.{0}) (p : Shape) :
    Adm M (fun X v => InternalCommutes M p X (v 4) (v 5) (v 6) (v 7)) := by
  have s := graphIn_adm_wide M 16 7 8 9 (by decide) (by decide) (by decide)
  have t := graphIn_adm_wide M 16 7 10 11 (by decide) (by decide) (by decide)
  have r := graphIn_adm_wide M 16 6 12 13 (by decide) (by decide) (by decide)
  have test (i a b c : Nat) (ha : 3 < a) (hb : 3 < b) (hc : 3 < c) :=
    ((member M 0 i).imp (((member M 1 i).imp (((member M 2 i).imp
      ((three_adm M a ha).iff (p.adm M b c hb hc))).all 2)).all 1)).all 0
  have l := test 4 12 8 10 (by decide) (by decide) (by decide)
  have q := test 5 13 9 11 (by decide) (by decide) (by decide)
  exact ((((s.imp (t.imp (((r.and (l.and q)).some 13).some 12))).all 11).all 10).all 9).all 8

theorem Commutes.image {p : Shape} (c : Commutes M p κ ρ H D) (y : FiniteCore M Y)
    (e : Elementary M Y X σ) (tx : M.isTrans X)
    (ky : M.mem κ Y) (ry : M.mem ρ Y) (hy : M.mem H Y) (dy : M.mem D Y) :
    Commutes M p (M.app σ κ) (M.app σ ρ) (M.app σ H) (M.app σ D) := by
  let a := fun i : Nat => if i = 4 then κ else if i = 5 then ρ else H
  have mem i (_ : i < 7) : M.mem (a i) Y := by
    unfold a
    split
    · exact ky
    split
    · exact ry
    exact hy
  have q : InternalCommutes M p Y κ ρ H D ↔
      InternalCommutes M p X (M.app σ κ) (M.app σ ρ) (M.app σ H) (M.app σ D) :=
    elementary_transfer_parameters e (commute_adm M p) 7 a dy mem
  exact (commute_iff (y.up e tx) (e.1.2 _ ky).1 (e.1.2 _ ry).1 (e.1.2 _ hy).1 (e.1.2 _ dy).1).mp
    (q.mp ((commute_iff y ky ry hy dy).mpr c))
end IU13B1.Neeman
