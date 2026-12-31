import Directed.Compose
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

theorem actV (d : Num A p) (e : Num A q) :
    FnV A (fun x => act (p x) (q x)) :=
  actD d.up e.up (Num.norm (V.last _))

theorem act_inside (n x : N M) : Inside (act n x) :=
  (actPC (o:=Null M) (kon n) (kon x) ident).1

/-- The literal alternating group on the first n symbols, represented
by permutations extended by identity, using closure inside the model. -/
def Even (n : N M) (f : Fn M) := ∀ W : M.obj,
  IU823FO.Table W (fun i => i) →
  (∀ g : Fn M, IU823FO.Table W g →
    ∀ a b c d, a < n → b < n → a ≠ b → c < n → d < n → c ≠ d →
    IU823FO.Table W (fun i => g (τ a b (τ c d i)))) →
  IU823FO.Table W f

theorem even_act (h : 1 < n) (a : i < order n) : Even n (act n i) := by
  intro W hid step
  let E := fun m => m ≤ n → ∀ x, x < order m → IU823FO.Table W (act m x)
  have d : LocalPred M E := by
    intro Γ A f m
    apply D.imp (m.le (Num.const n))
    apply D.allN
    let x := Num.norm (V.last A)
    exact (x.lt (orderD m.up)).imp (D.table (V.const W) (actV m.up x))
  have b : E (S 1) := by
    intro _ x _
    rw [show act (S 1) x = (fun i => i) from funext (act_two x)]
    exact hid
  have s : ∀ m, 1 < m → E m → E (S m) := by
    intro m v ih u x l
    obtain ⟨p,q⟩ := smaller v l
    have w := ih (.inr (Sle.mp u)) _ q
    by_cases e : block (order m) x = m
    · rw [show act (S m) x = act m (offset (order m) x) from
        funext fun j => by rw [act_step v,send,ite_eq_left e]]
      exact w
    rw [show act (S m) x = (fun j => act m (offset (order m) x)
      (τ 0 1 (τ m (block (order m) x) j))) from
      funext fun j => by rw [act_step v,send,ite_eq_right e]]
    exact step _ w 0 1 _ _ (llt (zle _) h) h (ne_of_lt (next _)) (Sle.mp u)
      (llt p (Sle.mp u)) (Ne.symm e)
  exact levels d b s h (refl _) _ a

theorem identity (h : 1 < n) : ∃ x, x < order n ∧ ∀ i, act n x i = i := by
  apply levels (E:=fun n => ∃ x, x < order n ∧ ∀ i, act n x i = i) _ _ _ h
  · intro Γ A f m
    apply D.exN
    let x := Num.norm (V.last A)
    let j := Num.norm (V.last A.up)
    exact (x.lt (orderD m.up)).and (D.allN ((actD m.up.up x.up j).eq j))
  · exact ⟨0,order_pos (next _),act_two _⟩
  rintro m v ⟨x,p,u⟩
  exact ⟨_,extends_letter v p (refl _),fun i => by rw [act_pack v p,send,ite_eq_left rfl,u]⟩

def Listed (n : N M) (f : Fn M) := ∃ x, x < order n ∧ ∀ i, act n x i = f i

theorem listedD {g : Γ → Fn M} (n : N M) (p : FnV A g) :
    D A (fun z => Listed n (g z)) := by
  let x := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  apply D.exN
  exact (x.lt (Num.const _)).and
    (D.allN ((actD (Num.const _) x.up i).eq (p.up.up.call i)))

theorem listed_set (n : N M) : ∃ W, ∀ g : Fn M, IU823FO.Table W g ↔ Listed n g := by
  obtain ⟨W,u⟩ := sep (M.power (M.power (M.power M.omega)))
    (p:=fun z => Listed n (val M z)) (listedD n (FnV.rd (V.root _)))
  refine ⟨W,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨z,m,h⟩
    exact h.fun_eq ▸ ((u z).mp m).2
  intro a
  obtain ⟨x,l,e⟩ := a
  have z : Inside g := funext e ▸ act_inside _ _
  obtain ⟨y,h⟩ := z
  exact ⟨y,(u y).mpr ⟨graph_bound h,by rw [h.fun_eq];exact ⟨x,l,e⟩⟩,h⟩

theorem alternating (h : 1 < n) (g : Fn M) : Even n g ↔ Listed n g := by
  constructor
  · intro e
    obtain ⟨W,b⟩ := listed_set n
    apply (b g).mp
    apply e W ((b _).mpr (identity h))
    intro f v a b' c d p q t u w z
    obtain ⟨x,l,y⟩ := (b f).mp v
    obtain ⟨k,j,r⟩ := pair_step h l p q t u w z
    exact (b _).mpr ⟨k,j,fun i => (r i).symm.trans (y _)⟩
  rintro ⟨x,l,e⟩
  rw [←funext e]
  exact even_act h l

end Alt
end Letter

end Product

end Directed
