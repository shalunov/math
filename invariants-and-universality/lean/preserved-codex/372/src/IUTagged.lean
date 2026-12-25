import IUDiagram

open Set
namespace InvariantsUniversality.ShaniFilter

variable {n : ℕ}

abbrev Tagged (n : ℕ) := Unit ⊕ Level n

def taggedRel : Tagged n → Tagged n → Prop
  | .inl _, .inl _ => True
  | .inr p, .inr q => shRel p q
  | _, _ => False

def entries (p : Level (n+1)) : ℕ → Value n :=
  lower n (fun i => p.val i.castSucc) (p.val (Fin.last n))

def meaning : Tagged (n+1) → Set (Value n)
  | .inl _ => ∅
  | .inr p => range (entries p)

end InvariantsUniversality.ShaniFilter
