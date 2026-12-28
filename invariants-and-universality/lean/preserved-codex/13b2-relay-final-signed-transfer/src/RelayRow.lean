import RelayFinite
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem ciTag (x i k a b : Nat) :
    codesIn (fun V _ r => r x = tag V (r i) (r k) (r a) (r b)) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciOrdered 1 (a+2) (b+2))
    (ciAnd (ciOrdered 0 (k+2) 1) (ciOrdered (x+2) (i+2) 0)))))
  intro V H h r m
  constructor
  · rintro ⟨_,_,_,_,l,g,t⟩
    change r x = V.ordered (r i) (V.ordered (r k) (V.ordered (r a) (r b)))
    exact t.trans (congrArg (V.ordered (r i))
      (g.trans (congrArg (V.ordered (r k)) l)))
  intro e
  have p := m x
  rw [e] at p
  have f := (Fragment.components h p).2
  exact ⟨_,(Fragment.components h f).2,_,f,rfl,rfl,e⟩

theorem ciRow (s i k a b : Nat) :
    codesIn (fun V _ r => Row V (r s) (r i) (r k) (r a) (r b)) := by
  apply ciChange (ciBex s (ciTag 0 (i+1) (k+1) (a+1) (b+1)))
  intro V H _ r _
  exact ⟨fun ⟨_,m,t⟩ => (congrArg (fun x => V.mem x (r s)) t).mp m,fun m => ⟨_,m,rfl⟩⟩

theorem ciMatches (a b j : Nat) :
    codesIn (fun V _ r => MatchesWord V (r a) (r b) (r j)) :=
  ciBall j (ciIff (ciMem 0 (a+1)) (ciMem 0 (b+1)))

theorem ciTerm (o c x i k : Nat) :
    codesIn (fun V _ r => Term V (r o) (r c) (r x) (r i) (r k)) :=
  ciAnd (ciBall o (ciBall (c+1) (ciBall (c+2) (ciImp (ciRow (x+3) (i+3) 2 1 0)
    (ciAnd (ciEq 2 (k+3)) (ciAnd (ciSub 1 (k+3)) (ciSub 0 (i+3))))))))
    (ciAnd (ciBall c (ciImp (ciSub 0 (k+1)) (ciBex (c+1)
      (ciAnd (ciRow (x+2) (i+2) (k+2) 1 0)
        (ciBall (c+2) (ciImp (ciRow (x+3) (i+3) (k+3) 2 0) (ciEq 0 1)))))))
    (ciBall k (ciBex (c+1) (ciBex (c+2) (ciBex (c+3) (ciBex (c+4)
      (ciAnd (ciRow (x+5) (i+5) (k+5) 3 2) (ciAnd (ciRow (x+5) (i+5) (k+5) 1 0)
        (ciAnd (ciMatches 3 1 4) (ciNot (ciEq 2 0)))))))))))

theorem ciStem (o c x : Nat) :
    codesIn (fun V _ r => Stem V (r o) (r c) (r x)) :=
  ciBex o (ciAnd (ciBall 0 (ciBex (o+2) (ciTerm (o+3) (c+3) (x+3) 1 0)))
    (ciBall (o+1) (ciBall (o+2) (ciBall (c+3) (ciBall (c+4)
      (ciImp (ciRow (x+5) 3 2 1 0) (ciMem 3 4)))))))

end IU13B2.Dyadic.InternalTree.Loom
