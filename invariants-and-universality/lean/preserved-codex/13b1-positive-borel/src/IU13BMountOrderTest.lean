import IU13BMountOrderLex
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

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

theorem Axes.iff_before (a : Axes M P ρ V d f g) (p : Local M P) (vp : M.mem V P)
    (xv : M.mem x V) (yv : M.mem y V) :
    ReadBefore M P d f g x y ↔ Before M d f g x y := by
  have xp := p.trans _ vp _ xv
  have yp := p.trans _ vp _ yv
  constructor
  · rintro ⟨_,ap,_,bp,_,cp,_,ip,_,jp,_,kp,w₁,w₂,w₃,w₄,w₅,w₆,t⟩
    rw [Before,map_at a.high ((graphIn_iff p.trans a.dp xp ap).mp w₁),
      map_at a.left ((graphIn_iff p.trans a.fp xp bp).mp w₂),
      map_at a.right ((graphIn_iff p.trans a.gp xp cp).mp w₃),
      map_at a.high ((graphIn_iff p.trans a.dp yp ip).mp w₄),
      map_at a.left ((graphIn_iff p.trans a.fp yp jp).mp w₅),
      map_at a.right ((graphIn_iff p.trans a.gp yp kp).mp w₆)]
    exact t
  intro t
  have at' {F z : M.obj} (fp : M.mem F P) (m : M.Map F V ρ) (u : M.mem z V) :
      M.mem (M.app F z) P ∧ graphIn M P F z (M.app F z) := by
    have l := (m.2 _ u).2
    have q := edge_mem p.trans fp l
    exact ⟨q,(graphIn_iff p.trans fp (p.trans _ vp _ u) q).mpr l⟩
  have A := at' a.dp a.high xv
  have B := at' a.fp a.left xv
  have C := at' a.gp a.right xv
  have I := at' a.dp a.high yv
  have J := at' a.fp a.left yv
  have K := at' a.gp a.right yv
  exact ⟨_,A.1,_,B.1,_,C.1,_,I.1,_,J.1,_,K.1,A.2,B.2,C.2,I.2,J.2,K.2,t⟩

theorem Axes.relation (a : Axes M P ρ V d f g) (p : Local M P) (vp : M.mem V P) :
    ∃ μ, M.mem μ P ∧ M.Rel V V μ (Before M d f g) := by
  obtain ⟨U,up,w⟩ := p.square vp
  have h := p.ordered a.fp a.gp
  have c := p.ordered a.dp h
  obtain ⟨μ,mp,t⟩ := p.sep up c (LexTest M) (lex_adm M)
  refine ⟨_,mp,fun z m => (w _).mp ((t _).mp m).1,?_⟩
  intro x y xv yv
  have xp := p.trans _ vp _ xv
  have yp := p.trans _ vp _ yv
  have o := p.ordered xp yp
  rw [←a.iff_before p vp xv yv]
  constructor
  · intro m
    obtain ⟨_,_,i,_,j,b,_,k,_,l,z,_,s,_,u,q,v⟩ := (t _).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans c i j).mp b)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans h k l).mp z)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans o s u).mp q)
    exact v
  intro m
  exact (t _).mpr ⟨(w _).mpr ⟨_,_,xv,yv,rfl⟩,_,a.dp,_,h,(ordered_in_iff p.trans c a.dp h).mpr rfl,
    _,a.fp,_,a.gp,(ordered_in_iff p.trans h a.fp a.gp).mpr rfl,
    _,xp,_,yp,(ordered_in_iff p.trans o xp yp).mpr rfl,m⟩
end Capacity
end IU13B1.Neeman
