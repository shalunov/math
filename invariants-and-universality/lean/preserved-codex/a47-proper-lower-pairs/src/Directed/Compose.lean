import Directed.Parity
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

def Composes (n m : N M) := m ≤ n →
  ∀ x y, x < order n → y < order m →
    ∃ z, z < order n ∧ ∀ i, act n x (act m y i) = act n z i

theorem compD (n : N M) : LocalPred M (Composes n) := by
  intro Γ A f m
  let x := Num.norm (V.last A)
  let y := Num.norm (V.last A.up)
  let z := Num.norm (V.last A.up.up)
  let i := Num.norm (V.last A.up.up.up)
  apply D.imp (m.le (Num.const _))
  apply D.allN;apply D.allN
  apply D.imp (x.up.lt (Num.const _))
  apply D.imp (y.lt (orderD m.up.up))
  apply D.exN
  apply D.and (z.lt (Num.const _))
  apply D.allN
  exact (actD (Num.const n) x.up.up.up (actD m.up.up.up.up y.up.up i)).eq
    (actD (Num.const n) z.up i)

theorem composes (h : 1 < n) (v : 1 < m) : Composes n m := by
  apply levels (compD n) _ _ v
  · intro _ x y l _
    exact ⟨x,l,fun i => by rw [act_two]⟩
  intro k p ih q x y l b
  obtain ⟨a,d⟩ := smaller p b
  have u := Sle.mp q
  obtain ⟨w,c,e⟩ := ih (.inr u) _ _ l d
  by_cases g : block (order k) y = k
  · exact ⟨w,c,fun i => by rw [act_step p,send,ite_eq_left g,e]⟩
  obtain ⟨z,t,s⟩ := pair_step h c (llt (zle _) h) h (ne_of_lt (next _)) u (llt a u) (Ne.symm g)
  exact ⟨z,t,fun i => by rw [act_step p,send,ite_eq_right g,e,s]⟩

def Agree (n x y z : N M) := ∀ i, i < n → act n x (act n y i) = act n z i

theorem agreePC (p : Computes o a) (q : Computes o b) (r : Computes o c) (s : Computes o f) :
    Check o (fun i => Agree (a i) (b i) (c i) (f i)) :=
  checkEvery (T:=fun i j => act (a i) (b i) (act (a i) (c i) j) = act (a i) (f i) j)
    (Check.eq (actPC (p.ap ident.left) (q.ap ident.left)
      (actPC (p.ap ident.left) (r.ap ident.left) ident.right))
      (actPC (p.ap ident.left) (s.ap ident.left) ident.right)) p

def operation : Fn M := seek (fun i => order (lo i)) (fun i j =>
  Agree (lo i) (lo (hi i)) (hi (hi i)) j)

theorem operationPC : Effective (M:=M) operation :=
  fun _ => seekPC (orderPC ident.left)
    (agreePC ident.left.left ident.left.right.left ident.left.right.right ident.right)

def mul (n x y : N M) := operation (cp n (cp x y))

theorem mul_spec (h : 1 < n) (a : i < order n) (b : j < order n) :
    mul n i j < order n ∧ ∀ k, act n i (act n j k) = act n (mul n i j) k := by
  obtain ⟨l,p,q⟩ := composes h h (refl _) _ _ a b
  have v := seek_found (E:=fun i j => Agree (lo i) (lo (hi i)) (hi (hi i)) j)
    (bound:=fun i => order (lo i)) (i:=cp n (cp i j)) (j:=l)
    (orderPC (o:=Null M) ident.left)
    (agreePC ident.left.left ident.left.right.left ident.left.right.right ident.right)
    (by rwa [lo_cp]) (by simp only [lo_cp,hi_cp];exact fun i _ => q i)
  simp only [lo_cp,hi_cp] at v
  have u : mul n i j < order n ∧ Agree n i j (mul n i j) := v
  refine ⟨u.1,fun k => ?_⟩
  rcases split_lt k n with y|y
  · exact u.2 k y
  rw [(permutes h b).1 k y,(permutes h a).1 k y,(permutes h u.1).1 k y]

theorem mul_latin (h : 1 < n) : Latin (order n) (mul n) := by
  constructor
  · exact fun a b => (mul_spec h a b).1
  intro i j k l a b c d z e
  have p (m : N M) : act n i (act n j m) = act n k (act n l m) := by
    rw [(mul_spec h a b).2,e,←(mul_spec h c d).2]
  rcases z with rfl|rfl
  · exact ⟨rfl,faithful h _ _ b d fun m => (permutes h a).2.1 _ _ (p m)⟩
  refine ⟨faithful h _ _ a c ?_,rfl⟩
  intro m
  obtain ⟨s,y⟩ := (permutes h b).2.2 m
  rw [←y,p]

def tower (M : Model.{u}) : Tower M where
  mul := operation
  machine := operationPC
  laws := fun _ l => mul_latin l

end Alt
end Letter

end Product

end Directed
