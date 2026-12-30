import IU13BMountBankBind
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
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

theorem atom_at (p : Local M X) (c : codes M n X A) (u : M.mem i n)
    (v : M.mem j n) {z : Prop} (d : atom M A D i j z) :
    TrueAt M X (fun Z e => Read M A Z e ∧ AtRow M Z i j z (e 0)) (Read M D) := by
  intro e h
  have tx := h 0 (by decide)
  change M.mem (e 0) A ∧ AtRow M X i j z (e 0) ↔ M.mem (e 0) D
  rw [d]
  apply and_congr_right
  intro m
  have r := (c _).mp m
  have ix := arg_left p.trans tx (r.2 _ u).2
  have jx := arg_left p.trans tx (r.2 _ v).2
  have a := r.2 _ u
  have b := r.2 _ v
  constructor
  · rintro ⟨_,x,_,y,l,q,f⟩
    rwa [map_at r ((graphIn_iff p.trans tx ix x).mp l),map_at r ((graphIn_iff p.trans tx jx y).mp q)]
  exact fun f => ⟨_,a.1,_,b.1,(graphIn_iff p.trans tx ix a.1).mpr a.2,
    (graphIn_iff p.trans tx jx b.1).mpr b.2,f⟩

theorem Ready.atom_case (z : Ready M m) (b : Book M X Y m U V K)
    (nw : M.mem n M.omega) (l₀ : codes M n X A) (r₀ : codes M n Y B)
    (u : M.mem i n) (v : M.mem j n) {p : Prop} (d : atom M A D i j p)
    (e : atom M B E i j p) : Wrote b (Read M D) (Read M E) :=
  ((z.domain b nw l₀ r₀).and (z.atomRows b nw u v p)).congr
    (atom_at b.tx l₀ u v d) (atom_at b.ty r₀ u v e)

end Bank
end IU13B1.Neeman
