import IU13BMountBankAtom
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

theorem vary_at (p : Local M X) (nw : M.mem n M.omega) (c : codes M n X A)
    (d : M.sub D A) (l₀ : Large.project M n X D i D') :
    TrueAt M X (fun Z e => Read M A Z e ∧ AnyRow M Z D i (e 0)) (Read M D') := by
  intro e h
  change M.mem (e 0) A ∧ AnyRow M X D i (e 0) ↔ M.mem (e 0) D'
  rw [l₀]
  constructor
  · rintro ⟨a,t,tx,td,test⟩
    exact ⟨_,td,(sameExcept_iff p.trans (h 0 (by decide)) tx
      ((c _).mp a) ((c _).mp (d _ td))).mp test⟩
  rintro ⟨t,td,g⟩
  have tx := p.rows _ nw _ g.2.1
  exact ⟨(c _).mpr g.1,_,tx,td,(sameExcept_iff p.trans
    (h 0 (by decide)) tx g.1 g.2.1).mpr g⟩

theorem Ready.vary_case (z : Ready M m) (b : Book M X Y m U V K)
    (nw : M.mem n M.omega) (l₀ : codes M n X A) (r₀ : codes M n Y B)
    (u : M.mem i n) (h : Wrote b (Read M D) (Read M E))
    (d : M.sub D A) (e : M.sub E B)
    (d' : Large.project M n X D i D') (e' : Large.project M n Y E i I') :
    Wrote b (Read M D') (Read M I') := by
  have a := Wrote.toSlot (i := 0) (j := 1) (p := fun x => M.mem x D) (q := fun x => M.mem x E)
    h (by decide) (by decide) (by decide)
  have v := (z.vary b).pin 2 (by decide) (M.omega_ord.1 _ nw _ u)
  have q : Wrote b (fun Z f => AnyRow M Z D i (f 0)) (fun Z f => AnyRow M Z E i (f 0)) :=
    (a.and v).some 1 (by decide)
  exact ((z.domain b nw l₀ r₀).and q).congr (vary_at b.tx nw l₀ d d') (vary_at b.ty nw r₀ e e')

end Bank
end IU13B1.Neeman
