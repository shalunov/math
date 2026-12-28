import RiseRetrieve
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}

def More (V : ZFCModel.{0}) (L A j F D z r : V.obj) :=
  V.mem r A ∧ ∃ t d, V.atPair F t d ∧ V.atPair L z t ∧ BelowOffer V L j d D z r

def Carries (V : ZFCModel.{0}) (L F B : V.obj) :=
  ∀ z r, V.atPair B z r → ∃ t d, V.atPair F t d ∧ V.atPair L z t ∧ V.atPair L r d

def ListedIn (V : ZFCModel.{0}) (D B : V.obj) :=
  ∀ z r, V.atPair B z r → V.mem r D

theorem fresh_front (it : Iteration V P L T D₀) (ha : V.mem a V.omegaTwo)
    (hj : V.mem j V.omegaTwo) (s : V.sub a j) (c : Cut V P a Q) (u : Cut V P j R)
    (e : Restricted V L R E) (o : V.Product P P B₁) (ca : Retrieval V P L A)
    (m : Front V P Q L A a b F) (q₀ : Reading.Master V R L A q)
    (pr : Bank13B2.Prefix V q a b) (t : Tracks V R L j q F)
    (d : DenseOn V P L D) (j₀ : V.mem j A) (d₀ : V.mem D A) :
    ∃ B, V.sub B B₁ ∧ Front V P R L A j q B ∧ Carries V L F B ∧ ListedIn V D B := by
  obtain ⟨_,r⟩ := V.relate R P (push L (push A (push j (push F (V.env D)))))
    (fun h => More V (h 2) (h 3) (h 4) (h 5) (h 6) (h 0) (h 1))
    (by unfold More BelowOffer Fits Bank13B2.Prefix; int16410)
  change V.Rel R P _ (More V L A j F D) at r
  let Z : Presentation (internalOrder (cut_order it.orderOn u)) := ⟨R,E,fun _ => Iff.rfl,e⟩
  have k := cut_order it.orderOn u
  obtain ⟨U,B,h,g,w⟩ := select_screen (graph_order Z) (fun _ e₀ => ((e _ _).mp e₀).1)
    q₀.1 r (by
      intro x i l
      have xq := ((e _ _).mp l).2.2
      obtain ⟨z,v,y,b',n,yx,yz,f⟩ := advance it ha c u (ord_mem V.laws.omegaTwo_spec.1.1 hj)
        s m q₀.1 pr t i xq
      obtain ⟨_,_,v₀,v₁,_⟩ := m.1 _ _ b'
      obtain ⟨t',r',u₀,j',p',h'⟩ := next_label it hj u v₀ d q₀ ca j₀ v₁ d₀ n
        (k.transitive _ _ _ n i q₀.1 yx xq) f
      exact ⟨_,_,u₀,(e _ _).mpr ⟨u₀,i,k.transitive _ _ _ u₀ n i j' yx⟩,d.1 _ h'.1,
        p',z,v,b',k.transitive _ _ _ u₀ n (cut_inside c u s _ (m.1 _ _ b').1) j' yz,h'⟩)
  have z (x y) (p : V.atPair B x y) : More V L A j F D x y := by
    rw [←map_at g p]
    exact w _ (pair_domain g p).1
  have raw (x y) (p : V.atPair B x y) := (e _ _).mp (h.1 _ (pair_domain g p).1)
  refine ⟨B,?_,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x b'
    obtain ⟨a',m',rfl⟩ := g.1 _ b'
    exact (o _).mpr ⟨_,_,((u _).mp ((e _ _).mp (h.1 _ m')).1).1,(g.2 _ m').1,rfl⟩
  · intro x y p
    obtain ⟨i,_,_,_,_,_,_,v⟩ := z _ _ p
    exact ⟨(raw _ _ p).1,(raw _ _ p).2.2,(pair_domain g p).2,i,v⟩
  · rintro x y a' b' p p' ⟨r',i,v,f⟩
    obtain rfl := h.2.1 x a' (pair_domain g p).1 (pair_domain g p').1
      ⟨_,i,(e _ _).mpr ⟨i,(raw _ _ p).1,v⟩,(e _ _).mpr ⟨i,(raw _ _ p').1,f⟩⟩
    exact (map_at g p).symm.trans (map_at g p')
  · intro x i p
    obtain ⟨y,k',r',m',v',f⟩ := h.2.2 _ ((e _ _).mpr ⟨i,q₀.1,p⟩)
    exact ⟨_,_,(g.2 _ k').2,_,m',((e _ _).mp v').2.2,((e _ _).mp f).2.2⟩
  · intro x y p
    obtain ⟨_,_,_,i,v,_,l,_⟩ := z _ _ p
    exact ⟨_,_,i,v,l⟩
  intro x y p
  obtain ⟨_,_,_,_,_,i,_⟩ := z _ _ p
  exact i

end IU13B2.Dyadic.InternalTree.Rise
