import IU13BMountLosCut
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}

structure Book (M : ZFCModel.{0}) (X Y : M.obj) (m : Nat) (U V K : M.obj) : Prop where
  high : 8 ≤ m
  left : codes M (num M m) X U
  right : codes M (num M m) Y V
  closed : Closed M (num M m) X Y U V K
  tx : Local M X
  ty : Local M Y

def Wrote (_b : Book M X Y m U V K) (p q : Pred M) :=
  ∃ D E, Represents M (num M m) X U D p ∧ Represents M (num M m) Y V E q ∧ M.atPair K D E

variable {b₀ : Book M X Y m U V K}

theorem Wrote.neg (p : Wrote b₀ p₁ p₂) :
    Wrote b₀ (fun Z v => ¬p₁ Z v) (fun Z v => ¬p₂ Z v) := by
  obtain ⟨D,E,d,e,z⟩ := p
  obtain ⟨A,a⟩ := difference M U D
  obtain ⟨B,b⟩ := difference M V E
  exact ⟨_,_,d.neg a,e.neg b,b₀.closed.neg _ _ z _ _ a b⟩

theorem Wrote.and (p : Wrote b₀ p₁ p₂) (q : Wrote b₀ q₁ q₂) :
    Wrote b₀ (fun Z v => p₁ Z v ∧ q₁ Z v) (fun Z v => p₂ Z v ∧ q₂ Z v) := by
  obtain ⟨D,E,d,e,z⟩ := p
  obtain ⟨A,B,a,b,h⟩ := q
  obtain ⟨F,f⟩ := intersection M D A
  obtain ⟨G,g⟩ := intersection M E B
  exact ⟨_,_,d.and a f,e.and b g,b₀.closed.conj _ _ _ _ z h _ _ f g⟩

theorem Wrote.some (p : Wrote b₀ p₁ p₂) (i : Nat) (hi : i < 8) :
    Wrote b₀ (fun Z v => ∃ z, M.mem z Z ∧ p₁ Z (Function.update v i z))
      (fun Z v => ∃ z, M.mem z Z ∧ p₂ Z (Function.update v i z)) := by
  obtain ⟨D,E,d,e,z⟩ := p
  have a := num_lt M (lt_of_lt_of_le hi b₀.high)
  obtain ⟨A,u⟩ := Emb.projection b₀.left d (num M i)
  obtain ⟨B,v⟩ := Emb.projection b₀.right e (num M i)
  exact ⟨_,_,d.some b₀.left a u,e.some b₀.right a v,b₀.closed.some _ a _ _ z _ _ u v⟩

end Bank
end IU13B1.Neeman
