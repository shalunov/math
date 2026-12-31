import Directed.Act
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

namespace Alt
variable {x₁ x₂ y₁ y₂ z₁ z₂ i₁ i₂ : N M}

theorem levels {E : N M → Prop} (d : LocalPred M E)
    (b : E (S 1)) (s : ∀ i, 1 < i → E i → E (S i)) (h : 1 < n) : E n := by
  obtain ⟨k,rfl⟩ := apart (Sle.mpr h)
  apply D.ind (r:=fun i => E (plus (S 1) i)) _ _ _ k
  · exact d ((Num.const _).add (Num.norm (V.root M)))
  · rw [p0];exact b
  intro i w
  rw [ps]
  exact s _ (Sle.mp (leP _ _)) w

def Permutes (n x : N M) :=
  (∀ i, n ≤ i → act n x i = i) ∧
  (∀ i j, act n x i = act n x j → i = j) ∧
  (∀ j, ∃ i, act n x i = j)

theorem permutesD (a : Num A p) (b : Num A q) : D A (fun z => Permutes (p z) (q z)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  let f := actD a.up b.up i
  exact (D.allN ((a.up.le i).imp (f.eq i))).and
    ((D.allN (D.allN ((f.up.eq (actD a.up.up b.up.up j)).imp (i.up.eq j)))).and
      (D.allN (D.exN ((actD a.up.up b.up.up j).eq i.up))))

theorem permutes (h : 1 < n) (p : k < order n) : Permutes n k := by
  apply levels (E:=fun n => ∀ k, k < order n → Permutes n k) _ _ _ h k p
  · intro Γ A f u
    let i := Num.norm (V.last A)
    exact D.allN ((i.lt (orderD u.up)).imp (permutesD u.up i))
  · intro k _
    exact ⟨fun i _ => act_two _ _,fun i j e => by rwa [act_two,act_two] at e,
      fun j => ⟨j,act_two _ _⟩⟩
  intro m v ih x l
  obtain ⟨a,b⟩ := smaller v l
  obtain ⟨o,u,t⟩ := ih _ b
  constructor
  · intro i q
    rw [act_step v,send_off v a (Sle.mp q)]
    exact o _ (.inr (Sle.mp q))
  constructor
  · intro i j e
    rw [act_step v,act_step v] at e
    have r := congrArg (undo m (block (order m) x)) (u _ _ e)
    rwa [undo_send,undo_send] at r
  intro j
  obtain ⟨i,r⟩ := t j
  exact ⟨undo m (block (order m) x) i,by rw [act_step v,send_undo,r]⟩

def Faithful (n : N M) :=
  ∀ x y, x < order n → y < order n → (∀ i, act n x i = act n y i) → x = y

theorem faithfulD : LocalPred M Faithful := by
  intro Γ A f a
  let x := Num.norm (V.last A)
  let y := Num.norm (V.last A.up)
  let i := Num.norm (V.last A.up.up)
  apply D.allN;apply D.allN
  exact (x.up.lt (orderD a.up.up)).imp ((y.lt (orderD a.up.up)).imp
    ((D.allN ((actD a.up.up.up x.up.up i).eq (actD a.up.up.up y.up i))).imp (x.up.eq y)))

theorem faithful (h : 1 < n) : Faithful n := by
  apply levels faithfulD _ _ h
  · intro i j p q _
    rw [order_two] at p q
    exact (anti (ltS.mp p) (zle _)).trans (anti (ltS.mp q) (zle _)).symm
  intro m v ih x y l r e
  obtain ⟨_,a⟩ := smaller v l
  obtain ⟨_,b⟩ := smaller v r
  let u := block (order m) x
  let z := block (order m) y
  have c := (permutes (tll v (.inr (next _))) r).2.1 u z
  have eq : u = z := by
    apply c
    rw [←e,act_step v,act_step v,send_j v,send_j v,
      (permutes v a).1 _ (refl _),(permutes v b).1 _ (refl _)]
  dsimp only [u,z] at eq
  have q : offset (order m) x = offset (order m) y := by
    apply ih _ _ a b
    intro i
    have w := e (undo m z i)
    rw [act_step v,act_step v,eq,send_undo] at w
    exact w
  have inv (k : N M) : pack (order m) (block (order m) k) (offset (order m) k) = k :=
    (split_spec (order_pos v) k).2
  exact (inv x).symm.trans (by rw [eq,q,inv])

end Alt
end Letter

end Product

end Directed
