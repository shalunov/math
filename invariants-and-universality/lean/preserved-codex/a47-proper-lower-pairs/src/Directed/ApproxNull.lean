import Directed.ApproxError
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}

theorem rounded_stage (d : Stages X T₀) (q : Computes (bit X) f) : Stages X (rounded T₀ f) := by
  constructor
  · rintro _ _ _ _ e ⟨j,l,h,g⟩
    exact ⟨j,l,h,fun v => g (d.localAt _ _ _ _ (flip (e.mono h)) v)⟩
  · rintro _ _ _ e _ ⟨j,l,h,g⟩
    exact ⟨j,tll l e,ll h e,g⟩
  unfold rounded
  apply checkSome _ ident.right.left
  have e := (ident (o:=bit X)).left.left.left.pair ident.right
  have u := q.ap (e.pair (ident.left.left.right.add e).succ)
  exact (Check.le u ident.left.right.left).both (d.check e u ident.left.right.right).neg

theorem rounded_covers (p : PiThree T₀ Z) (f : Fn M) : lim (rounded T₀ f) Z := by
  intro v
  obtain ⟨j,h⟩ := p (lo v)
  let t := f (cp (cp (lo v) j) (S (plus (hi v) (cp (lo v) j))))
  exact ⟨plus (S j) t,j,tll (next _) (leP _ _),leQ _ _,h _⟩

theorem rounded_null (ad : AD M) (d : Stages X T₀) (u : realizes T₀ U) (q : Inside f)
    (a : ∀ i k, NearStage U i k (f (cp i k))) (p : ∀ k, Thin (PiThree T₀) k) (k : N M) :
    Thin (lim (rounded T₀ f)) k := by
  let L (i : N M) Z := ¬T₀ i (f (cp i (S (plus (S k) i)))) Z ∧ ∃ n, T₀ i n Z
  have r : ChoiceDef M L := by
    intro Γ A i x b c
    exact (CohenInternal.stageVarD d b
      ((FnV.fixed q).call (b.cp (((Num.const (S k)).add b).s))) c).neg.and
      (IU823FO.D.exN (CohenInternal.stageVarD d b.up (Num.norm (IU823FO.V.last A)) c.up))
  have s (i) : Thin (L i) (plus (S k) (S i)) := by
    rw [ps]
    exact late_thin d u (a _ _)
  apply ((p (S k)).either (thin_sum ad r s)).sub
  intro Z z
  by_cases h : PiThree T₀ Z
  · exact .inl h
  obtain ⟨i,b⟩ := Classical.not_forall.mp h
  obtain ⟨t,j,_,_,g⟩ := z (cp i (S k))
  simp only [lo_cp,hi_cp] at g
  exact .inr ⟨cp i j,g,byContradiction fun v => b ⟨j,fun n e => v ⟨n,e⟩⟩⟩

end Game

end Observation

end Directed
