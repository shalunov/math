import RelayBallots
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

theorem ciExcludes (P T p x y : Nat) :
    codesIn (fun V _ r => Excludes V (r P) (r T) (r p) (r x) (r y)) := by
  apply ciOr (ciBex x (ciNot (ciPossible (P+1) (p+1) (ciVote (P+2) (T+2) 0 1 (y+2)))))
  apply ciChange (ciSome (ciSome (ciAnd (ciBelow (P+2) (p+2) 0) (ciAnd (ciEntry (y+2) 1 0)
    (ciNot (ciPossible (P+2) (p+2) (ciSeats (T+3) 0 (x+3) 2)))))))
  intro V H h r i
  constructor
  · exact fun ⟨_,_,_,_,g⟩ => ⟨_,_,g⟩
  rintro ⟨b,t,k,m,z⟩
  obtain ⟨d,e⟩ := entry_inside h (i y) m
  exact ⟨_,d,_,e,k,m,z⟩

theorem ciTicket (P T p x y : Nat) :
    codesIn (fun V _ r => Ticket V (r P) (r T) (r p) (r x) (r y)) :=
  ciOr (ciBallot T p x y) (ciExcludes P T p x y)

theorem ciPoss (P T p x y : Nat) :
    codesIn (fun V _ r => Poss V (r P) (r T) (r p) (r x) (r y)) :=
  ciOr (ciVote P T p x y)
    (ciNot (ciPossible P p (ciVote (P+1) (T+1) 0 (x+1) (y+1))))

theorem ciInv (P T p x y : Nat) :
    codesIn (fun V _ r => Inv V (r P) (r T) (r p) (r x) (r y)) :=
  ciOr (ciSeats T p x y)
    (ciNot (ciPossible P p (ciSeats (T+1) 0 (x+1) (y+1))))

theorem ciTrans (x : Nat) : codesIn (fun V _ r => V.isTrans (r x)) :=
  ciBall x (ciSub 0 (x+1))

theorem ciAbove : portableLaw (fun V H _ _ => cutAbove V H) := by
  apply ciChange (ciAll (ciAll (ciSome (ciAnd (ciTrans 0) (ciAnd (ciMem 2 0) (ciMem 1 0))))))
  intro V H _ r _
  exact ⟨fun m a b i j => m _ i _ j,fun m a i b j => m a b i j⟩

theorem ambient_above (M : Presentation O) (g : Generic O G)
    (h : Universe V k χ H) (p : V.mem M.carrier H) (c : V.Product H M.carrier Z) :
    cutAbove (extension M g) (g.name Z) := by
  intro x y i j
  have dom := (ambient_semantics M g c).domain
  obtain ⟨a,r,rfl⟩ := (dom x).mp i
  obtain ⟨b,s,rfl⟩ := (dom y).mp j
  obtain ⟨T,m,n,u,v⟩ := cut_above h _ _ r s
  obtain ⟨_,l,w⟩ := ambient_set M g h p c m
  refine ⟨_,l,?_,(w _).mpr ⟨_,u,rfl⟩,(w _).mpr ⟨_,v,rfl⟩⟩
  intro x d y e
  obtain ⟨a',r',rfl⟩ := (w _).mp d
  obtain ⟨b',_,_,t,rfl⟩ := (g.members y a').mp e
  exact (w _).mpr ⟨_,(Fragment.components n (n _ r' _ t)).1,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
