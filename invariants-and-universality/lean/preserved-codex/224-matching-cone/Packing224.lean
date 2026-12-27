import Mux224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}
variable {n k l : N M} {D Δ Z : M.obj}

def bitAt (M : Model.{u}) (r s : M.obj) (n k : N M) :=
  bit (IU222FO.row M r (read M s (lo (addr n k)).v)) (hi (addr n k))

def packedTape (M : Model.{u}) (r s : M.obj) (n : N M) := tape (bitAt M r s n)

theorem packD {r s : Γ → M.obj} {n : Γ → N M}
    (x : V A r) (y : V A s) (z : Num A n) :
    RV A (fun t => packedTape M (r t) (s t) (n t)) := by
  let a := addrD z.up (Num.norm (V.last A))
  exact FnV.tape (t:=fun t => bitAt M (r t) (s t) (n t))
    (bitD (RV.view (x.up.rd (y.up.rd a.lo.v))) a.hi)

theorem packBit (r s : M.obj) (n k : N M) : bit (packedTape M r s n) k =
    bit (IU222FO.row M r (read M s (lo (addr n k)).v)) (hi (addr n k)) := by
  have f : Inside (bitAt M r s n) := by
    apply graph_exists
    let a := addrD (Num.const n) (Num.norm (V.root M))
    exact bitD (RV.view ((V.const r).rd ((V.const s).rd a.lo.v))) a.hi
  exact (f.bit_tape k).trans (bit_bool _ _)

theorem packSucc (r s : M.obj) (n : N M) :
    packedTape M r s (S n) =
      join (IU222FO.row M r (read M s (S n).v)) (packedTape M r s n) := by
  apply Real.by_bit
  intro k
  rcases parity k with ⟨j,rfl|rfl⟩
  · rw [packBit,addrEven,lo_cp,hi_cp]
    exact (join_spec _ _ j).1.symm
  rw [packBit,addrOdd,← packBit]
  exact (join_spec _ _ j).2.symm

theorem pack_le (r s : M.obj) (n : N M) (x : Real M) :
    TLe (packedTape M r s n) x ↔
      ∀ i, i ≤ n → TLe (IU222FO.row M r (read M s i.v)) x := by
  apply D.ind (r:=fun k => TLe (packedTape M r s k) x ↔
    ∀ i, i ≤ k → TLe (IU222FO.row M r (read M s i.v)) x) _ _ _ n
  · apply D.iff
    · exact D.TLe (packD (V.const _) (V.const _) (Num.norm (V.root _))) (RV.const _)
    unfold IU222FO.row; cone224
  · have e : packedTape M r s 0 = IU222FO.row M r (read M s (0:N M).v) := by
      apply Real.by_bit; intro k; rw [packBit,addr0,lo_cp,hi_cp]
    rw [e]; exact ⟨fun p i h => (anti h (zle i)).symm ▸ p,fun p => p 0 (refl _)⟩
  intro j h
  rw [packSucc]
  constructor
  · rintro p i (rfl|l)
    · exact (join_l _ _).trans p
    · exact h.mp ((join_r _ _).trans p) i (ltS.mp l)
  exact fun p => join_le (p _ (refl _)) (h.mpr (fun _ a => p _ (.inr (ltS.mpr a))))

end Joined224
