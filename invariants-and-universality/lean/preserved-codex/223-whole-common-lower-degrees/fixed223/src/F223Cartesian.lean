import F223Balance
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}
variable {i₀ j₀ w₀ : N M} {P R : Real M → Prop}
variable {Z Z' : N M → Prop} {A₁ B₁ C₁ : N M → N M → Prop}

def marked (X : N M → Prop) (A : N M → Prop) (t : Prop) := count (side X A t)

def matchAt (U V : N M → Prop) (i : N M) := U (lo i) ↔ V (hi i)

theorem split_grid {A B : N M → Prop} (x : finite X) (y : finite Y')
    (a : LocalPred M A) (b : LocalPred M B) (t : Prop) :
    marked (grid X Y') (matchAt A B) t =
    plus (area (marked X A True) (marked Y' B t)) (area (marked X A False) (marked Y' B (¬t))) := by
  have u := grid_card (side_card x.1 x.2 a True) (side_card y.1 y.2 b t)
  have v := grid_card (side_card x.1 x.2 a False) (side_card y.1 y.2 b (¬t))
  apply IU821FO.Card.value
  apply u.add v
  · exact fun _ z h => h.1.2.mp (z.1.2.mpr trivial)
  intro i
  by_cases l : A (lo i) <;> by_cases k : B (hi i) <;> by_cases s : t <;>
    simp [side,grid,blocks,matchAt,l,k,s]

theorem match_bound {A B : N M → Prop} (x : finite X) (y : finite Y')
    (a : LocalPred M A) (b : LocalPred M B) :
    marked (grid X Y') (matchAt A B) True ≤
      plus (marked (grid X Y') (matchAt A B) False)
        (area (spanN (marked X A True) (marked X A False))
          (spanN (marked Y' B True) (marked Y' B False))) := by
  rw [split_grid x y a b,split_grid x y a b,not_true_eq_false,not_false_eq_true]
  exact area_balance _ _ _ _

theorem match_square {A : N M → Prop} (x : finite X) (a : LocalPred M A) :
    marked (grid X X) (matchAt A A) True =
      plus (marked (grid X X) (matchAt A A) False)
        (area (spanN (marked X A True) (marked X A False))
          (spanN (marked X A True) (marked X A False))) := by
  rw [split_grid x x a a,split_grid x x a a,not_true_eq_false,not_false_eq_true]
  exact area_square _ _

theorem match_balanced {A B : N M → Prop} (x : finite X) (y : finite Y')
    (a : LocalPred M A) (b : LocalPred M B) (z : marked X A True = marked X A False) :
    marked (grid X Y') (matchAt A B) True = marked (grid X Y') (matchAt A B) False := by
  rw [split_grid x y a b,split_grid x y a b,not_true_eq_false,not_false_eq_true,z,IU823FO.comm]

def coefficient (n : N M) (X : N M → Prop) (w : N M) :=
  spanN (factor n X w True) (factor n X w False)

theorem side_seq {A : N M → N M → Prop} (x : LocalPred M X) (z : SeqDef M A)
    (t : Prop) : SeqDef M (fun i => side X (A i) t) := by
  intro Γ A' i j u v
  by_cases s : t
  · exact ((x v).and (z u v)).congr (fun _ => by simp [side,s])
  exact ((x v).and (z u v).neg).congr (fun _ => by simp [side,s])

theorem coefficient_in (n : N M) (d : LocalPred M X) : Inside (coefficient n X) := by
  let i := Num.norm (V.root M)
  have u (t : Prop) : Num (base M) (fun z => factor n X (asN M z) t) :=
    SeqDef.size (F:=fun w => side X (fun j => sign n w (unword j)) t)
      (side_seq (A:=fun w j => sign n w (unword j)) d (fun w j => signD n w (unwordD j)) t) i
  exact graph_exists (spanND (u _) (u _))

end IU223FO.Fixed
