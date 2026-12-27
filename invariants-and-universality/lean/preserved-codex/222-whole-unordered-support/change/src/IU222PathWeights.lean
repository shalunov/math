import IU222RatioEnvelope
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}

variable {d u : N M} {W : Fn M}

def Costs (P : Real M → Prop) (X Y : Real M → Real M) (r s : Real M)
    (d j u : N M) (W : Fn M) :=
  ∀ i, j ≤ i → i < u → 0 < W i ∧
    ¬Part P X Y r s (baseAt 0 d i) d (W (S i)) (weighted (pow d) (W i))

theorem extend (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (h : Path P X Y r s) (z : Inside W) (g : Costs P X Y r s d j u W)
    (e : j ≤ u) :
    ¬Prefix P X Y r s (baseAt 0 d u) (weighted (pow (baseAt 0 d j)) (W u))
      (weighted (pow (baseAt 0 d u)) (W j)) := by
  let Q := fun t => ¬Prefix P X Y r s (baseAt 0 d t) (weighted (pow (baseAt 0 d j)) (W t))
    (weighted (pow (baseAt 0 d t)) (W j))
  have H (t) : plus j t ≤ u → Q (plus j t) := by
    refine D.ind (r:=fun t => plus j t ≤ u → Q (plus j t)) ?_ ?_ ?_ t
    · let i := (Num.const j).add (Num.norm (V.root M))
      let l := baseD (Num.const 0) (Num.const d) i
      exact (i.le (Num.const _)).imp (aboveD p x y (digitTests x)
        (((Num.const 0).cp l).cp ((Num.const 0).cp (cylD (RV.const r) l))) (Num.const _)
        (weightedD (Num.const _) ((FnV.fixed z).call i))
        (weightedD (stretchD (Num.const 1) l) (Num.const _)) (RV.const s)).neg
    · rw [p0]
      exact fun _ v => nlt (refl _) (part_unit p x y v)
    intro b v w
    rw [ps] at w ⊢
    have a := Sle.mp w
    obtain ⟨c,l⟩ := g _ (leP _ _) a
    unfold Q
    rw [base_s]
    exact part_step h (v (.inr a)) l c
  obtain ⟨t,b⟩ := IU821FO.apart e
  exact show Q u from b ▸ H t (.inl b.symm)

end Likelihood
end IU222FO.Decode
