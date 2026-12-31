import Directed.Letters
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

theorem dataPC (a : Computes o x₀) : Computes o (fun k => data k (x₀ k)) :=
  ident.right.ifz a (((compDiv o).ap a).left)

theorem enter (e : Effective π) (a : Inside x₀) :
    Computes (bit (name π x₀)) x₀ := by
  let x := fun k => data k (x₀ k)
  have z : Inside x := (dataPC (Computes.self a)).1
  let w := Computes.self (bitIn (name π x₀))
  have h : TLe (code x) (name π x₀) := by
    have d : Inside (codeFn x) :=
      ((Check.eq ((Computes.self z).ap ident.left) ident.right).choose (kon 1) (kon 0)).1
    apply (w.ap (((ident.left.pair (kon (S 1))).pair ident.right).pair (kon 0))).cong
    intro k
    rw [code,d.bit_tape,name_bit e a,←show bank (lo k) (hi k) =
      cp (cp (cp (lo k) (S 1)) (hi k)) 0 from rfl,question_saved]
    simp only [codeFn,x]
    split <;> simp_all
  have u := codeRead z h
  have t : Computes (bit (name π x₀)) (fun i => fuse (x i) (bit (name π x₀) i)) :=
    w.ifz (u.add u) (u.add u).succ
  apply (ident.right.ifz u t).cong
  intro i
  simp only [x,data]
  split
  · rfl
  next l =>
    rw [name_bit e a]
    simp only [question,ite_eq_right l,fuse_parts]

def digits (e : Effective π) (a : Inside x₀) : Digits (name π x₀) :=
  ⟨x₀,enter e a,namePC e (Computes.self a)⟩

theorem name_inj (e : Effective π) (a : Inside x₀) (b : Inside y₀)
    (q : name π x₀ = name π y₀) : x₀ = y₀ := by
  funext k
  have h (l) : question π x₀ l = question π y₀ l := by
    rw [←name_bit e a,←name_bit e b,q]
  have w := h (bank k (data k (x₀ k)))
  rw [question_saved,question_saved,ite_eq_left rfl] at w
  have t : data k (y₀ k) = data k (x₀ k) := by
    split at w
    · assumption
    exact (nz w).elim
  by_cases r : hi k = 0
  · simpa only [data,ite_eq_left r] using t.symm
  simp only [data,ite_eq_right r] at t
  have z := h k
  simp only [question,ite_eq_right r] at z
  exact (fuse_parts _).symm.trans (by rw [←t,z,fuse_parts])

end Product

end Directed
