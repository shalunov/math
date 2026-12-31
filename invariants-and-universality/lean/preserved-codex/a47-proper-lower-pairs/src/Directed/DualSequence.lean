import Directed.DualMargin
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

theorem interruptedD {s : Γ → N M} (k : Num A p) (m : Num A q) (u : FnV A a₀)
    (t : Num A s) :
    Num A (fun z => size (interrupt (s z) (p z) (q z) (a₀ z)) (q z)) :=
  Predictor.measureD (P:=fun z => interrupt (s z) (p z) (q z) (a₀ z)) m
    (panelD t.up.up (allocationD k.up.up m.up.up u.up.up (RV.view (V.last A.up)))).neg

theorem marginD (a : LocalPred M U₀) (n : N M) (k : Num A p) (m : Num A q)
    (u : FnV A a₀) : D A (fun z => marginAt U₀ n (p z) (q z) (a₀ z)) := by
  apply D.allN
  let t := Num.norm (V.last A)
  exact (a t).imp ((t.lt k.up).imp
    ((timesD (Num.const 17) (stretchD (Num.const 1) m.up)).lt
      (timesD (Num.const (32*pow (S (S n)))) (interruptedD k.up m.up u.up t))))

theorem readND (t : RV A x) (u : Num A p) : Num A (fun z => readTag (x z) (p z)) :=
  minD (A:=A) (P:=fun z y => bit (x z) (cp (p z) y) = 1)
    ((bitD t.up (u.up.cp (Num.norm (V.last A)))).eq (Num.const 1))

theorem readD (t : RV A x) : FnV A (fun z => readTag (x z)) :=
  readND t.up (Num.norm (V.last A))

theorem read_code (h : Inside f) : readTag (IU823FO.code f) = f :=
  funext fun i => read_agree h (fun _ _ => rfl) (next (cp i (f i)))

theorem finite_sequence (ad : AD M) (a : LocalPred M U₀) (z : blocked U₀ n) :
    ∃ (m : Fn M) (F : N M → Fn M), Inside m ∧ GridFamily F ∧
      ∀ k, marginAt U₀ n k (m k) (F k) := by
  let P := fun k x => marginAt U₀ n k (readTag (fstTape x) 0) (readTag (sndTape x))
  have d : ChoiceDef M P := fun k t =>
    marginD a n k ((readD (fstD t)).call (Num.const _)) (readD (sndD t))
  have v (k) : ∃ x, P k x := by
    obtain ⟨m,g,w,l⟩ := finite_distribution a z k
    refine ⟨join (IU823FO.code (fun _ => m)) (IU823FO.code g),?_⟩
    simpa only [P,fst_join,snd_join,read_code (inside_const m),read_code w] using l
  obtain ⟨H,u⟩ := real_choice ad d v
  exact ⟨fun k => readTag (fstTape (entry M H k)) 0, fun k => readTag (sndTape (entry M H k)),
    graph_exists ((readD (fstD (entryD (V.const H) (Num.norm (V.root M))))).call (Num.const _)),
    fun k => readD (sndD (entryD (V.const H) k)),u⟩

end Game

end Observation

end Directed
