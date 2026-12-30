import IU13BMountBankTuple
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
variable {b₀ : Book M X Y m U V K}

def RowTest (M : ZFCModel.{0}) (p : Prop) : Pred M :=
  fun Z v => AtRow M Z (v 2) (v 3) p (v 0)

def VarTest (M : ZFCModel.{0}) : Pred M := fun Z v => SameExcept M Z (v 0) (v 1) (v 2)
def TupTest (M : ZFCModel.{0}) : Pred M := fun Z v => Tuple M Z (v 0) (v 2)

theorem row_adm (M : ZFCModel.{0}) (p : Prop) : Adm M (RowTest M p) := by
  have u := graphIn_adm M 0 2 4 (by decide) (by decide) (by decide)
  have v := graphIn_adm M 0 3 5 (by decide) (by decide) (by decide)
  exact ((u.and (v.and (tests M 4 5 p))).some 5).some 4

theorem var_adm (M : ZFCModel.{0}) : Adm M (VarTest M) := by
  have u := graphIn_adm M 0 3 4 (by decide) (by decide) (by decide)
  have v := graphIn_adm M 1 3 4 (by decide) (by decide) (by decide)
  exact (((equal M 3 2).neg).imp ((u.imp v).all 4)).all 3

def Space (M : ZFCModel.{0}) (m : Nat) (p : Pred M) :=
  ∀ {X Y U V K : M.obj} (b : Book M X Y m U V K), Wrote b p p

theorem extra (a : Adm M p₁) : ∃ k : Nat, ∀ m : Nat, k ≤ m → Space M m p₁ := by
  obtain ⟨k,x⟩ := a
  refine ⟨k,?_⟩
  intro m z X Y U V K b
  obtain ⟨D,E,d,e,f⟩ := x m z _ _ _ _ b.left b.right
  exact ⟨_,_,d,e,f _ b.closed⟩

structure Ready (M : ZFCModel.{0}) (m : Nat) : Prop where
  high : 8 ≤ m
  tuple : Space M m (TupTest M)
  row : ∀ p, Space M m (RowTest M p)
  vary : Space M m (VarTest M)

theorem prepare (M : ZFCModel.{0}) : ∃ k, ∀ m, k ≤ m → Ready M m := by
  obtain ⟨a,u⟩ := extra (tuple_adm M)
  obtain ⟨b,v⟩ := extra (row_adm M True)
  obtain ⟨c,w⟩ := extra (row_adm M False)
  obtain ⟨d,y⟩ := extra (var_adm M)
  refine ⟨a+b+c+d+8,fun m _ => ⟨by omega,u _ (by omega),?_,y _ (by omega)⟩⟩
  intro p
  by_cases h : p
  · rw [eq_true h]
    exact v _ (by omega)
  rw [eq_false h]
  exact w _ (by omega)

end Bank
end IU13B1.Neeman
