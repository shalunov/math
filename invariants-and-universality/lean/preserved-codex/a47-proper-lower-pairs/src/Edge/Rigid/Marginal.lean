import Edge.Rigid.ActualTree
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

def Marginal (d : N M) (T : N M → N M → N M) :=
  (∀ x y, x < d → y < d → T x y < d) ∧
  ∀ y, y < d → ∀ x x', x < d → x' < d → T x y = T x' y → x = x'

theorem Marginal.reindex (u : Marginal d T) (m : Matrix T) (a : Inside f) (p : y < d) :
    sigma d (fun x => f (T x y)) = sigma d f :=
  let z := fun x h => u.1 x y h p
  rearrange (col m y) a z (u.2 y p) (fun _ h => perm_onto (col m y) z (u.2 _ p) h)

theorem independence {R' Z' : Real M}
    (z : rankAt m Z = rankAt m Z')
    (e : numeral (letters M) (tailAt B i j (draws R) (draws Z)) m =
      numeral (letters M) (tailAt B i j (draws R') (draws Z')) m) :
    rankAt m R = rankAt m R' := by
  let g := letters M
  have a := expand_inside g R
  have b := expand_inside g R'
  have A := expand_range g R
  have D := expand_range g R'
  have c := expand_inside g Z
  have v := expand_range g Z
  have y := tail_same B i j (R:=R') rfl z
  have s := numeral_same g (tail_in b c B i j)
    (tail_in b (expand_inside g Z') B i j) y
  have l := tail_range A v B i j
  have h := tail_range D v B i j
  have p := numeral_inj (tail_in a c B i j) (tail_in b c B i j)
    (g:=g) (fun x _ => l x) (fun x _ => h x) (e.trans s.symm)
  have r := (conditional_transport c v B i j).reflect a b (fun x _ => A x) (fun x _ => D x) p
  exact (draws_num _ _).symm.trans ((numeral_same g a b r).trans (draws_num _ _))

theorem located_eq {R' : Real M} (a : rankAt k R = rankAt k R')
    (l : Located k m d x (draws R)) (h : Located k m d x (draws R')) :
    rankAt m R = rankAt m R' := by
  have e := (draws_num R k).trans (a.trans (draws_num R' k).symm)
  exact (draws_num R m).symm.trans (l.trans ((congrArg (fun r => Letter.pack d r x) e).trans
    (h.symm.trans (draws_num R' m))))

theorem Aligned.marginal (c : Aligned B n t i j k m d P Q T) : Marginal d T := by
  refine ⟨fun x y a b => (c x y a b).1,?_⟩
  intro y b x x' l v z
  obtain ⟨R,Z,_,p,q,u,h,s⟩ := (c x y l b).2
  obtain ⟨R',Z',_,p',q',u',h',s'⟩ := (c x' y v b).2
  have r := (draws_num R k).symm.trans ((p.trans p'.symm).trans (draws_num R' k))
  have w := (draws_num Z k).symm.trans ((q.trans q'.symm).trans (draws_num Z' k))
  have g := tail_same B i j r w
  have e := numeral_same (letters M) (tail_in (expand_inside _ R) (expand_inside _ Z) B i j)
    (tail_in (expand_inside _ R') (expand_inside _ Z') B i j) g
  rw [z] at s
  have E := independence (located_eq w h h')
    (s.trans ((congrArg (fun a => Letter.pack d a _) e).trans s'.symm))
  have W := (draws_num R m).trans (E.trans (draws_num R' m).symm)
  exact (pack_inj l v (u.symm.trans (W.trans u'))).2

end Edge.Rigid
