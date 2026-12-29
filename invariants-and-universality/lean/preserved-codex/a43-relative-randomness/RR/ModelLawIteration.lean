import RR.ModelErrorFunction
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Trial
open Path
variable {w l d b : N M} {B : Bi M} {A' : Moves M} {G : Real M → Prop}
variable {g : Real M → Real M} {c : Coins A'.m} {p q z : Op M}

theorem lift_rows (ad : AD M) {c : Coins m} (o : m = pow d) (q : Op M)
    {X Y : N M → Real M → Real M} (u : FamilyD M X) (v : FamilyD M Y) (f : Inside a)
    (w : ∀ i, i < eight m → Distance (X i) (Y i) b (a i)) :
    Distance (foldRows c q X) (foldRows c q Y) (plus b d) (sigma (eight m) a) := by
  subst m
  exact ⟨rows_discrepancy ad c q u v f (fun i h => (w i h).1),
    rows_discrepancy ad c q v u f (fun i h => (w i h).2)⟩

def Estimate (a : Moves M) (G : Real M → Prop) (z : Op M) (x r : Real M)
    (B : Bi M) (d n : N M) :=
  ∀ w l, labels w l (eight a.m) →
    Distance (trial z r n (Path.encode w l)) (B (Path.act a.T w l x))
      (times n d) (err a G n (Path.act a.T w l x))

theorem estimateD (a : Moves M) (u : Region M G) (z : Op M) (x r : Real M)
    (v : BiD B) (d : N M) :
    LocalPred M (Estimate a G z x r B d) := by
  intro Γ A I i
  apply D.allN
  apply D.allN
  let j := (Num.norm (V.last A)).up
  let k := Num.norm (V.last A.up)
  let p := actD a.stepD j k (RV.const x)
  apply D.imp (labelsD j k _)
  apply distanceD _ _ (timesD i.up.up (Num.const _)) (errD a u i.up.up p)
  · intro Δ U f Y g t
    exact trialD z (RV.const _) (V.pull (r:=f) i.up.up.v g) (V.pull (r:=f) (encodeD j k).v g) t
  intro Δ U f Y g t
  exact v (V.pull (r:=f) p.v g) t

theorem estimate_good (a : Clean A' G) (v : Field (fun x => (g x).v))
    (f : WorksOn A' g G p q) (sol : Solves c p q z)
    (e : ∀ x, G x → ∀ y, B x y = visible g x) (h : G x)
    (d n : N M) (b : labels w l (eight A'.m)) (u : G (Path.act A'.T w l x)) :
    Distance (trial z (visible g x) n (Path.encode w l)) (B (Path.act A'.T w l x))
      (times n d) (err A' G n (Path.act A'.T w l x)) := by
  rw [funext (accurate sol a v f h n b u),funext (e _ u),err_good A' a.1 n u]
  exact ⟨exact_price _ _,exact_price _ _⟩

theorem estimate (ad : AD M) (a : Clean A' G) (v : Field (fun x => (g x).v))
    (f : WorksOn A' g G p q) (sol : Solves c p q z)
    (o : A'.m = pow d) (u : BiD B) (e : ∀ x, G x → ∀ y, B x y = visible g x)
    (t : B = update A' c q B) (h : G x) (n : N M) :
    Estimate A' G z x (visible g x) B d n := by
  apply D.ind (r:=Estimate A' G z x (visible g x) B d)
    (estimateD A' a.1 z x (visible g x) u d (Num.norm (V.root M))) _ _ n
  · intro w l b
    by_cases s : G (Path.act A'.T w l x)
    · exact estimate_good a v f sol e h d 0 b s
    rw [err0 A' a.1,seed,ite_eq_right s,times0]
    exact ⟨unit_price _ _,unit_price _ _⟩
  intro j ih w l b
  by_cases s : G (Path.act A'.T w l x)
  · exact estimate_good a v f sol e h d (S j) b s
  let y := Path.act A'.T w l x
  let X := fun i => trial z (visible g x) j (Engine.node i (Path.encode w l))
  let Y := fun i => B (A'.T i y)
  have r : FamilyD M X := branchD z _ _ _
  have m : FamilyD M Y := fun i t => u (A'.stepD i (RV.const _)) t
  have step (i) (p : i < eight A'.m) : Distance (X i) (Y i) (times j d)
      (err A' G j (A'.T i y)) := by
    obtain ⟨t,b',a',v'⟩ := extension A'.stepD b p x
    have g := ih _ _ b'
    rw [a',v'] at g
    exact g
  have eq : B y = foldRows c q Y := congrFun t y
  rw [sol.2,errS A' a.1,flow,ite_eq_right s,timesS]
  change Distance (foldRows c q X) (B y) _ _
  rw [eq]
  exact lift_rows (c:=c) ad o q r m (err_inside A' a.1 j y) step

end Trial

end Shift
end Lottery
end Listing
end RR.Internal
