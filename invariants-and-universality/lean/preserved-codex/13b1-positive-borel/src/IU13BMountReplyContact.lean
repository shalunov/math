import IU13BMountReplyRaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree
def Contact (N : ZFCModel.{0}) (U Zero Bit h n l k t u v s x Raw y Z : N.obj) : Prop :=
  ∃ B, N.mem B U ∧ ∃ D, N.mem D U ∧ ∃ A, N.mem A U ∧ 
  PacketAt N B n l k t u v Zero s ∧ D = N.ordered h B ∧ A = N.ordered D x ∧
  N.atPair Raw A y ∧ Z = N.ordered Bit D

theorem Contact_code (Zero Bit h n l k t u v s x Raw y Z : Nat) :
    Scope.codesIn (fun N U r => Contact N U (r Zero) (r Bit) (r h) (r n) (r l) (r k) (r t) (r u) (r v) (r s) (r x) (r Raw) (r y) (r Z)) :=
  Scope.changeCode (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (packet_code 2 (n+3) (l+3) (k+3) (t+3) (u+3) (v+3) (Zero+3) (s+3))
      (Scope.ciAnd (Scope.ciOrdered 1 (h+3) 2)
      (Scope.ciAnd (Scope.ciOrdered 0 1 (x+3))
      (Scope.ciAnd (Scope.ciEntry (Raw+3) 0 (y+3))
      (Scope.ciOrdered (Z+3) (Bit+3) 1))))))))
    (fun _ _ _ => Iff.rfl)

def Progress (N : ZFCModel.{0}) (U Zero Bit Edges Reach Score First Hist Len Nxt flag want Z x y : N.obj) : Prop :=
  ∃ Y, N.mem Y U ∧ ∃ i, N.mem i U ∧ ∃ j, N.mem j U ∧ 
  N.mem x Bit ∧ N.mem y Hist ∧ N.atPair Len y Nxt ∧
  Y = N.ordered Zero y ∧ N.atPair Edges Z Y ∧ N.mem Y Reach ∧
  N.atPair Score Y i ∧ N.atPair Score Z j ∧ N.mem i j ∧
  (flag = Zero → x = want) ∧ (flag ≠ Zero → N.atPair First Z Y)

theorem Progress_code (Zero Bit Edges Reach Score First Hist Len Nxt flag want Z x y : Nat) :
    Scope.codesIn (fun N U r => Progress N U (r Zero) (r Bit) (r Edges) (r Reach) (r Score) (r First) (r Hist) (r Len) (r Nxt) (r flag) (r want) (r Z) (r x) (r y)) :=
by
  have a := Scope.ciAnd (Scope.ciMem (x+3) (Bit+3)) (Scope.ciAnd (Scope.ciMem (y+3) (Hist+3)) (Scope.ciEntry (Len+3) (y+3) (Nxt+3)))
  have b := Scope.ciAnd (Scope.ciOrdered 2 (Zero+3) (y+3)) (Scope.ciAnd (Scope.ciEntry (Edges+3) (Z+3) 2) (Scope.ciMem 2 (Reach+3)))
  have c := Scope.ciAnd (Scope.ciEntry (Score+3) 2 1) (Scope.ciAnd (Scope.ciEntry (Score+3) (Z+3) 0) (Scope.ciMem 1 0))
  have d := Scope.ciAnd (Scope.ciImp (Scope.ciEq (flag+3) (Zero+3)) (Scope.ciEq (x+3) (want+3)))
      (Scope.ciImp (Scope.ciNot (Scope.ciEq (flag+3) (Zero+3))) (Scope.ciEntry (First+3) (Z+3) 2))
  refine Scope.changeCode (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd a (Scope.ciAnd b (Scope.ciAnd c d)))))) ?_
  intro N U r
  constructor
  · rintro ⟨Y,mY,i,mi,j,mj,⟨bx,hy,le⟩,⟨eq,ed,ry⟩,⟨sy,sz,ij⟩,ef,of'⟩
    exact ⟨Y,mY,i,mi,j,mj,bx,hy,le,eq,ed,ry,sy,sz,ij,ef,of'⟩
  rintro ⟨Y,mY,i,mi,j,mj,bx,hy,le,eq,ed,ry,sy,sz,ij,ef,of'⟩
  exact ⟨Y,mY,i,mi,j,mj,⟨bx,hy,le⟩,⟨eq,ed,ry⟩,⟨sy,sz,ij⟩,ef,of'⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
