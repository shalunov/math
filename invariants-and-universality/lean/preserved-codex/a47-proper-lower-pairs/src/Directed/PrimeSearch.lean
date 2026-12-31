import Directed.Constructed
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

namespace PrimeRow
variable {u₀ p₀ q₀ h₀ : N M}

def Divides (d n : N M) := ∃ k, times k d = n

def Factor (d n : N M) := 1 < d ∧ Divides d n

def Prime (n : N M) := 1 < n ∧ ∀ d, d < n → ¬Factor d n

theorem factor_check (h : Computes o a) (l : Computes o b) :
    Check o (fun i => Factor (a i) (b i)) := by
  have u := checkSome (T:=fun i k => times k (a i) = b i)
    (Check.eq (factorPC ident.right (h.ap ident.left)) (l.ap ident.left)) l.succ
  apply ((Check.lt (kon 1) h).both u).congr
  intro i
  constructor
  · rintro ⟨v,k,_,p⟩
    exact ⟨v,k,p⟩
  rintro ⟨v,k,p⟩
  have z := grow (llt (zle _) v) k
  rw [p] at z
  exact ⟨v,k,ltS.mpr z,p⟩

theorem prime_check (h : Computes o a) : Check o (fun i => Prime (a i)) :=
  (Check.lt (kon 1) h).both
    (checkEvery (T:=fun i j => ¬ Factor j (a i)) (factor_check ident.right (h.ap ident.left)).neg h)

theorem Divides.chain (v : Divides i j) (w : Divides j k) : Divides i k := by
  obtain ⟨x,rfl⟩ := v
  obtain ⟨y,rfl⟩ := w
  exact ⟨times y x,(Grid.chain _ _ _).symm⟩

theorem has_prime (v : 1 < n) : ∃ d, Prime d ∧ Divides d n := by
  have e : ∃ d, Factor d n := ⟨n,v,1,by rw [times_comm,times_one]⟩
  have h : Check (Null M) (fun d => Factor d n) := factor_check ident (kon _)
  obtain ⟨d,⟨z,m⟩,l⟩ := Machine.least (h.localPred (Num.norm (V.root M))) e
  exact ⟨d,⟨z,fun i t f => l i t ⟨f.1,f.2.chain m⟩⟩,m⟩

theorem misses_next (h : 1 < d) (v : Divides d i) : ¬Divides d (S i) := by
  obtain ⟨x,rfl⟩ := v
  rintro ⟨y,r⟩
  have a : x < y :=
    (split_lt _ _).resolve_right fun t =>
      nlt (Grid.scaled_mono t d) (by rw [r];exact next _)
  have b := Grid.scaled_mono (Sle.mpr a) d
  rw [timesS,r,←plus_one] at b
  exact nlt (drop_add b) h

def fact (n : N M) := iter 1 (fun i y => times y (S i)) n

theorem factPC (v : Computes o a) : Computes o (fun i => fact (a i)) :=
  loop (s:=fun _ j y => times y (S j)) v (kon 1) (factorPC ident.right.right ident.right.left.succ)

theorem factD (v : Num A p) : Num A (fun z => fact (p z)) :=
  (FnV.fixed (factPC (o:=Null M) ident).1).call v

theorem fact_step (n : N M) : fact (S n) = times (fact n) (S n) :=
  iter_succ _ (s:=fun j y => times y (S j)) (fun a b => timesD b a.s) _

theorem fact_pos (n : N M) : 0 < fact n := by
  apply D.ind (r:=fun i => 0 < fact i) _ _ _ n
  · exact (Num.const _).lt (factD (Num.norm (V.root M)))
  · rw [fact,iter_zero _ (s:=fun j y => times y (S j)) (fun a b => timesD b a.s)];exact next _
  intro i h
  rw [fact_step]
  exact tll h (grow (ltS.mpr (zle i)) _)

end PrimeRow

end Product

end Directed
