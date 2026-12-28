import RelayUnions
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

theorem ciSupport (P N a q : Nat) :
    codesIn (fun V _ r => Support V (r P) (r N) (r a) (r q)) :=
  (ciBex P (ciAnd (ciEntry (N+1) (q+1) 0) (ciSub 0 (a+1))))

theorem ordered_inside (h : V.isTrans H) (m : V.mem z H) (e : z = V.ordered x y) :
    V.mem x H ∧ V.mem y H :=
  Fragment.components h ((congrArg (fun x => V.mem x H) e).mp m)

theorem ciStemAt (s q : Nat) : codesIn (fun V _ r => StemAt V (r s) (r q)) := by
  apply ciChange (ciSome (ciOrdered (q+1) (s+1) 0))
  intro V H h r i
  exact ⟨fun ⟨_,_,m⟩ => ⟨_,m⟩,fun ⟨_,m⟩ => ⟨_,(ordered_inside h (i q) m).2,m⟩⟩

theorem ciClash (a t : Nat) :
    codesIn (fun V _ r => FirstTrace.Clash V (r a) (r t)) := by
  apply ciChange (ciSome (ciSome (ciSome (ciAnd (ciEntry (a+3) 2 1) (ciAnd (ciEntry (t+3) 2 0) (ciNot (ciEq 1
      0)))))))
  intro V H h r k
  constructor
  · exact fun ⟨_,_,_,_,_,_,m⟩ => ⟨_,_,_,m⟩
  rintro ⟨_,_,_,u,v,w⟩
  obtain ⟨i,j⟩ := entry_inside h (k a) u
  exact ⟨_,i,_,j,_,(entry_inside h (k t) v).2,u,v,w⟩

theorem ciPin (P Q N s a : Nat) :
    codesIn (fun V _ r => Pin V (r P) (r Q) (r N) (r s) (r a)) := by
  apply ciOr _ (ciBall Q (ciImp (ciStemAt (s+1) 0) (ciBall (P+1) (ciImp (ciEntry (N+2) 1 0) (ciClash (a+2)
      0)))))
  apply ciChange (ciSome (ciBex (Q+1) (ciAnd (ciOrdered 0 (s+2) 1) (ciAnd (ciSupport (P+2) (N+2) (a+2) 0)
      (ciBall 1 (ciHas (a+3) 0))))))
  intro V H h r k
  exact ⟨fun ⟨_,_,m⟩ => ⟨_,m⟩,fun ⟨_,_,m,t,w⟩ =>
    ⟨_,(ordered_inside h (h _ (k Q) _ m) t).2,_,m,t,w⟩⟩

theorem ciTick (P Q N w a b : Nat) :
    codesIn (fun V _ r => Tick V (r P) (r Q) (r N) (r w) (r a) (r b)) := by
  apply ciChange (ciSome (ciSome (ciSome (ciSome (ciSome (ciAnd (ciOrdered (a+5) 4 2) (ciAnd (ciEntry (w+5) 4 0)
      (ciAnd (ciSucc 4 3) (ciAnd (ciOrdered (b+5) 3 1) (ciAnd (ciSub 2 1) (ciPin (P+5) (Q+5) (N+5) 0
      1)))))))))))
  intro V H h r k
  constructor
  · exact fun ⟨_,_,_,_,_,_,_,_,_,_,t⟩ => ⟨_,_,_,_,_,t⟩
  rintro ⟨_,_,_,_,_,m,l,g,t,y⟩
  obtain ⟨n,p⟩ := ordered_inside h (k a) m
  obtain ⟨i,q⟩ := ordered_inside h (k b) t
  exact ⟨_,n,_,i,_,p,_,q,_,(entry_inside h (k w) l).2,m,l,g,t,y⟩

theorem ciTrack (v n a : Nat) :
    codesIn (fun V _ r => ∃ b, V.atPair (r v) (r n) b ∧ b = V.ordered (r n) (r a)) := by
  apply ciChange (ciSome (ciAnd (ciEntry (v+1) (n+1) 0) (ciOrdered 0 (n+1) (a+1))))
  intro V H h r k
  exact ⟨fun ⟨_,_,m⟩ => ⟨_,m⟩,fun ⟨_,m,t⟩ => ⟨_,(entry_inside h (k v) m).2,m,t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
