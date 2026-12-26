import IU4102ArbitraryLadderPacking
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RankRequest (L a I z n r : V) : Prop :=
  (∃ k, val I k n ∧ rel L a k r) ∨ ((¬ ∃ k, val I k n) ∧ r = z)

def rankRequestF (L a I z n r : Nat) : F :=
  alt (ex (both (valF (I+1) 0 (n+1)) (relF (L+1) (a+1) 0 (r+1)))) <|
    both (.imp (ex (valF (I+1) 0 (n+1))) .bot) (.eq r z)

theorem rankRequestS (s : Nat → V) (L a I z n r : Nat) :
    sat (rankRequestF L a I z n r) s ↔ RankRequest (s L) (s a) (s I) (s z) (s n) (s r) := by
  simp only [rankRequestF,RankRequest,orS,andS,exS,valS,relS,sat,push,Not]

theorem actualSourceRankRequests (H : ZF V) {w a L D I z : V} (lad : ladder w a L)
    (za : z ∈ a) (dom : ∀ n, n ∈ D ↔ LadderDomain L a n)
    (gI : maps I D w) (ii : inj I) :
    ∃ M, maps M w a ∧ ∀ k n r, val I k n → rel L a k r → val M n r := by
  obtain ⟨M,gM,eM⟩ := makeGraph H ⟨w,fun _ => Iff.rfl⟩ (RankRequest L a I z)
    (ex (both (pairF 1 2 0) (rankRequestF 3 4 5 6 2 0)))
    (push L (push a (push I fun _ => z))) (by intros; simp only [exS,andS,pairS,rankRequestS,push])
    (by
      rintro n r _ (⟨k,_,kr⟩|⟨_,e⟩)
      · exact ladderRankBelow lad kr
      · exact e.symm ▸ za)
    (by
      intro n nw
      by_cases active : ∃ k, val I k n
      · obtain ⟨k,kn⟩ := active
        obtain ⟨r,kr⟩ := (dom k).mp (typed gI kn).1
        refine ⟨r,fun r' => ⟨?_,fun e => .inl ⟨k,kn,e.symm ▸ kr⟩⟩⟩
        rintro (⟨k',kn',kr'⟩|⟨no,_⟩)
        · have e := ii k' k n kn' kn
          subst k'
          exact ladderRankUnique lad kr' kr
        · exact (no ⟨k,kn⟩).elim
      · refine ⟨z,fun r => ⟨?_,fun e => .inr ⟨active,e⟩⟩⟩
        rintro (⟨k,kn,_⟩|⟨_,e⟩)
        · exact (active ⟨k,kn⟩).elim
        · exact e)
  exact ⟨M,gM,fun k n r kn kr => (eM n r).mpr ⟨(typed gI kn).2,.inl ⟨k,kn,kr⟩⟩⟩

/-- There is an actual model-internal injection between the
coordinates of any two allowed limit ladders, sending each
source rank to a sufficiently high target rank. This handles
the identity-ladder cases allowed by the numbered statement,
not just the cofinal ω case of the spaced raw presentation. -/
theorem actualLadderCoordinateComparison (H : ZF V) {w a L L' : V}
    (hw : omega w) (ha : ord a) (la : lim a) (ca : emb (el a) (el w))
    (old : ladder w a L) (new : ladder w a L') :
    ∃ G, graph G (LadderDomain L a) (LadderDomain L' a) ∧ inj G ∧
      ∀ k l r, val G k l → rel L a k r → ∃ s, rel L' a l s ∧ le r s := by
  obtain ⟨D,_,dom,⟨I,gI,ii⟩,_,_⟩ := topLadderCoordinateCarrier H hw ha la old ca
  obtain ⟨D',oD',dom',_,⟨start,startD'⟩,later⟩ := topLadderCoordinateCarrier H hw ha la new ca
  obtain ⟨z,za⟩ : ∃ z, z ∈ a := Classical.byContradiction fun no => la.1 (fun z za => no ⟨z,za⟩)
  obtain ⟨M,gM,eM⟩ := actualSourceRankRequests H old za dom gI ii
  obtain ⟨K,gK,iK,high⟩ := actualAnyLadderMessageSlots H hw ha la new oD' dom' later gM startD'
  obtain ⟨G,gG,eG⟩ := chain H gI gK
  have ed : el D = LadderDomain L a := funext fun k => propext (dom k)
  have ed' : el D' = LadderDomain L' a := funext fun k => propext (dom' k)
  refine ⟨G,ed' ▸ ed ▸ gG,?_ ,?_⟩
  · intro k j l kl jl
    obtain ⟨n,kn,nl⟩ := (eG k l).mp kl
    obtain ⟨m,jm,ml⟩ := (eG j l).mp jl
    exact ii k j n kn ((iK m n l ml nl) ▸ jm)
  · intro k l r kl kr
    obtain ⟨n,kn,nl⟩ := (eG k l).mp kl
    exact high n l nl r (eM k n r kn kr)

end IU4102.Native
