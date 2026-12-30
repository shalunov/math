import IU13BMountBankLetter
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

def Digit (M : ZFCModel.{0}) (a : M.obj) : Pred M := fun _ v => v 2 = a

theorem Book.zero (b : Book M X Y m U V K) :
    Wrote b (Digit M M.empty) (Digit M M.empty) := by
  have q := (b.memAt 3 2 (by decide) (by decide)).neg.all 3 (by decide)
  have h {Z : M.obj} (tz : M.isTrans Z) :
      TrueAt M Z (fun Z v => ∀ z, M.mem z Z → ¬ M.mem z (v 2)) (Digit M M.empty) := by
    intro v hv
    change (∀ z, M.mem z Z → ¬ M.mem z (v 2)) ↔ v 2 = M.empty
    exact ⟨fun a => M.laws.ext _ _ (fun z => ⟨fun h => (a _ (tz _ (hv 2 (by decide)) _ h) h).elim,
      fun h => (M.laws.empty_spec _ h).elim⟩),fun e z _ => e.symm ▸ M.laws.empty_spec z⟩
  exact q.congr (h b.tx.trans) (h b.ty.trans)

theorem Book.next (b : Book M X Y m U V K) (an : M.mem a M.omega)
    (w : Wrote b (Digit M a) (Digit M a)) :
    Wrote b (Digit M (M.succ a)) (Digit M (M.succ a)) := by
  have p := (b.memAt 4 3 (by decide) (by decide)).neg.imp (b.eqAt 4 3 (by decide) (by decide))
  have t := ((b.memAt 4 2 (by decide) (by decide)).iff p).all 4 (by decide)
  have c := Wrote.toSlot (i := 2) (j := 3) (p := fun x => x = a) (q := fun x => x = a)
    w (by decide) (by decide) (by decide)
  have h {Z : M.obj} (tz : Local M Z) :
      TrueAt M Z (fun Z v => ∃ x, M.mem x Z ∧ x = a ∧
        ∀ y, M.mem y Z → (M.mem y (v 2) ↔ (¬ M.mem y x → y = x))) (Digit M (M.succ a)) := by
    intro v hv
    have ax := tz.trans _ tz.nat _ an
    have sx := tz.trans _ tz.nat _ (M.laws.infinity.1.2 _ an)
    change (∃ x, M.mem x Z ∧ x = a ∧ ∀ y, M.mem y Z →
      (M.mem y (v 2) ↔ (¬M.mem y x → y = x))) ↔ v 2 = M.succ a
    constructor
    · rintro ⟨_,_,rfl,t⟩
      apply M.laws.ext
      intro y
      constructor
      · intro yv
        rw [M.mem_succ]
        exact or_iff_not_imp_left.mpr ((t _ (tz.trans _ (hv 2 (by decide)) _ yv)).mp yv)
      exact fun ys => (t _ (tz.trans _ sx _ ys)).mpr
        (fun q => (M.mem_succ _ _ |>.mp ys).resolve_left q)
    intro e
    refine ⟨_,ax,rfl,fun y _ => ?_⟩
    rw [e,M.mem_succ,or_iff_not_imp_left]
  exact ((c.and t).some 3 (by decide)).congr (h b.tx) (h b.ty)

end Bank
end IU13B1.Neeman
