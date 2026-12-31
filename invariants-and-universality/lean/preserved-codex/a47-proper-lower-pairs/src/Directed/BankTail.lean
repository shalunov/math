import Directed.IndexedFees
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

def bankSpec (U : Real M) (T₀ : N M → N M → Real M → Prop) (f : Fn M) :=
  ∀ t Z, stage U 0 t Z ↔ banked T₀ f 0 t Z

theorem stage_CE (d : Stages X T₀) (u : ∀ n Z, stage U 0 n Z ↔ T₀ 0 n Z) :
    CE X U := by
  let L := fun n => slice (stage U 0 n) n
  have c : Check (bit X) (fun i => L (lo i) (hi i)) := by
    apply ((levelPC ident.left ident.right).both (d.check (kon 0) ident.left ident.right)).congr
    intro i
    rw [show L (lo i) = slice (stage U 0 (lo i)) (lo i) from rfl,
      slice_iff (stageL _ _ _),u]
  let h := fun i w => if L i w then (1 : N M) else 0
  have e := Computes.tab (r:=h) (lastWordPC (o:=bit X) ident).succ (c.choose (kon 1) (kon 0))
  refine ⟨_,e.pair (countLevelPC (T:=L) c ident (fun _ _ ⟨x,a,_⟩ => ⟨x,a⟩)),fun n => ?_⟩
  rw [lo_cp,hi_cp]
  refine ⟨fun w => ?_,rfl⟩
  have a : Inside (h n) := graph_exists (Num.cond
    (testRow (T:=L) c n (Num.norm (V.root M))) (Num.const 1) (Num.const 0))
  rw [Mask,lo_tab]
  change _ ↔ L n w
  by_cases b : w < S (lastWord n)
  · rw [look_tab a b]
    by_cases z : L n w <;> simp [b,h,z,nz]
  exact iff_of_false (fun t => b t.1) (fun ⟨x,u,_⟩ => b (ltS.mpr (level_le _ _ ⟨x,u⟩)))

theorem bank_tail (ad : AD M) (d : Stages X T₀) (q : Inside f)
    (z : ∀ i, _root_.Edge.cheap T₀ (f i) (S i)) (k : N M) :
    Thin (fun Z => ∃ i, k ≤ i ∧ ∃ n, T₀ (f i) n Z) (S k) := by
  let L i Z := ∃ n, T₀ (f (plus k i)) n Z
  have l : ChoiceDef M L := by
    intro Γ A i x p t
    apply IU823FO.D.exN
    exact CohenInternal.stageVarD d ((FnV.fixed q).call ((Num.const k).add p)).up
      (Num.norm (IU823FO.V.last A)) t.up
  have h (i) : Thin (L i) (plus (S k) (S i)) := by
    rw [sp,ps]
    exact row_thin d (z _)
  apply (thin_sum ad l h).sub
  rintro Z ⟨i,v,u⟩
  obtain ⟨j,rfl⟩ := apart v
  exact ⟨j,u⟩

theorem bank_half (ad : AD M) (d : Stages X T₀) (q : Inside f)
    (z : ∀ i, _root_.Edge.cheap T₀ (f i) (S i)) (u : bankSpec U T₀ f) : Cap U 1 1 := by
  intro n
  apply clopen_price (stageR U 0 n) (stageL _ _ _)
  apply (bank_tail ad d q z 0).sub
  intro Z v
  obtain ⟨i,_,t⟩ := (u _ _).mp v
  exact ⟨i,zle _,_,t⟩

end Game

end Observation

end Directed
