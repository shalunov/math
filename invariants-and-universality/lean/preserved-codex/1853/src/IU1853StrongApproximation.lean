import IU1853SingleCombType

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- All infinite strong binary embeddings used by the original decoder. -/
abbrev Tree := {φ : BinNode → BinNode // StrongBinary φ}

def height (T : Tree) (n : ℕ) : ℕ := (T.val (List.replicate n false)).length

theorem height_strict (T : Tree) : StrictMono (height T) := by
  obtain ⟨l,hl,he⟩ := T.property.2.2
  have h : height T = l := by
    funext n
    simp only [height,he,List.length_replicate]
  rwa [h]

theorem height_eq (T : Tree) (x : BinNode) : (T.val x).length = height T x.length := by
  obtain ⟨_,_,he⟩ := T.property.2.2
  simp only [height,he,List.length_replicate]

theorem height_ge (T : Tree) (n : ℕ) : n ≤ height T n := (height_strict T).id_le n

def Subtree (S T : Tree) : Prop := range S.val ⊆ range T.val

def Agree (n : ℕ) (S T : Tree) : Prop :=
  ∀ x : BinNode, x.length < n → S.val x = T.val x

def Refines (n : ℕ) (S T : Tree) : Prop := Subtree S T ∧ Agree n S T

/-- Todorcevic (6.1) on the canonical binary coordinates. -/
def approx (n : ℕ) (T : Tree) : Set BinNode :=
  T.val '' {x : BinNode | x.length < n}

def compose (T S : Tree) : Tree := ⟨T.val ∘ S.val,T.property.comp S.property⟩

theorem compose_subtree (T S : Tree) : Subtree (compose T S) T := by
  rintro _ ⟨x,rfl⟩
  exact mem_range_self (S.val x)

theorem Subtree.trans {S T U : Tree} (h : Subtree S T) (h' : Subtree T U) :
    Subtree S U := Set.Subset.trans h h'

theorem Agree.mono {m n : ℕ} {S T : Tree} (h : Agree n S T) (hm : m ≤ n) :
    Agree m S T := fun x hx => h x (hx.trans_le hm)

theorem Agree.symm {n : ℕ} {S T : Tree} (h : Agree n S T) :
    Agree n T S := fun x hx => (h x hx).symm

theorem Agree.trans {n : ℕ} {S T U : Tree} (h : Agree n S T) (h' : Agree n T U) :
    Agree n S U := fun x hx => (h x hx).trans (h' x hx)

theorem Agree.approx_eq {n : ℕ} {S T : Tree} (h : Agree n S T) :
    approx n S = approx n T := Set.image_congr fun x hx => h x hx

theorem Refines.trans {n : ℕ} {S T U : Tree} (h : Refines n S T) (h' : Refines n T U) :
    Refines n S U := ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem Refines.mono {m n : ℕ} {S T : Tree} (h : Refines n S T) (hm : m ≤ n) :
    Refines m S T := ⟨h.1,h.2.mono hm⟩

#print axioms height_strict
#print axioms Agree.approx_eq
#print axioms Refines.trans

end InvariantsUniversality.Return.CountableSeparation.Milliken
