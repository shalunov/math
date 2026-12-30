import FirstJump.Minima.Internal.Basic
import FirstJump.Internal.Shifted.Adjoin
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

variable {K : Real M → Prop} {m r : Real M}

/-- Lexicographic minimum on the internal Cantor space. -/
def Minimum (K : Real M → Prop) (m : Real M) :=
  K m ∧ ∀ x, K x → Minima.Internal.LexLE m x

theorem minimumD {U : Γ → Real M → Prop}
    (l : RV A x) (a : D A (fun z => U z (x z)))
    (d : D A.up (fun z => U z.1 (view M z.2))) : D A (fun z => Minimum (U z) (x z)) := by
  apply D.and a
  apply allR
  apply D.imp d
  apply D.allN
  let y := (RV.view (V.last A)).up
  let i := Num.norm (V.last A.up)
  exact (agreeD l.up.up y i).imp (((bitD l.up.up i).eq (Num.const 1)).imp ((bitD y i).eq (Num.const 1)))

theorem Minimum.unique (p : Minimum K m) (q : Minimum K r) : m = r := by
  have v (n : N M) : Agree m r n := by
    apply D.ind (r:=fun i => Agree m r i) _ _ _ n
    · exact agreeD (RV.const _) (RV.const _) (Num.norm (V.root M))
    · exact fun _ t => (lt0 _ t).elim
    intro j h i e
    rcases ltS.mp e with rfl|u
    · have a := p.2 _ q.1 _ h
      have b := q.2 _ p.1 _ (fun i l => (h i l).symm)
      unfold bit at *
      split <;> split <;> simp_all only [ite_true,ite_false,Ne.symm nz,false_implies,true_implies]
    exact h _ u
  exact Real.by_bit (fun i => v _ _ (next i))

end FirstJump.Internal.Shifted
