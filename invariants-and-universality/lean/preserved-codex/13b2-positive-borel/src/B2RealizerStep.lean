import B2ActiveMoves
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

/-- K is the internal move/height incidence for the given witness.
    Lower realizations are indexed by rounds. The move extension clause
    is local, before the least-index choice is imposed. -/
structure witnessMoves (V : ZFCModel.{0}) (R F P I d K H L : V.obj) : Prop where
  initial : ∃ α, V.mem α H ∧ V.atPair K (V.app F (V.app I V.empty)) α
  shrink : ∀ n α, V.mem n V.omega → V.mem α H →
    V.atPair K (V.app F (V.app I n)) α → ∃ β, V.mem β α ∧ V.mem β H ∧ V.atPair L n β
  extendMove : ∀ n β, V.mem n V.omega → V.mem β H → V.atPair L n β →
    ∀ b, V.mem b V.omega → ∃ e, V.mem e V.omega ∧ V.mem b e ∧
      (∀ j, V.mem j e → V.mem (V.app d (V.app F j)) (V.app d (V.app F e))) ∧
      V.atPair K (V.app F e) β ∧
      (∀ k, V.mem k V.omega → (n = k ∨ V.mem n k) →
        V.mem (V.app d (V.app F (V.app I k))) (V.app d (V.app F e)) →
        V.atPair R (V.app P (V.succ k)) (V.app F e))

theorem witnessMoves.next (h : witnessMoves V R F P I d K H L)
    (p : choiceRun V R F P I d) (m : V.Map F V.omega D)
    (nw : V.mem n V.omega) (a : V.mem α H) (b : V.atPair K (V.app F (V.app I n)) α) :
    ∃ j β, V.mem j V.omega ∧ V.mem n j ∧ V.mem β α ∧ V.mem β H ∧
      V.atPair K (V.app F (V.app I j)) β := by
  obtain ⟨β,u,v,g⟩ := h.shrink _ _ nw a b
  obtain ⟨t,w,l⟩ := choice_prefix_bound p.indices nw
  obtain ⟨e,z,c,o,r,s⟩ := h.extendMove _ _ nw v g _ w
  have k := V.omega_ord.2.1 _ z _ c
  obtain ⟨j,y,i,f⟩ := p.hits nw z (fun j q => k _ (l j q)) o s m
  exact ⟨j,β,y,i,u,v,f.symm ▸ r⟩

theorem witnessMoves.excluded (h : witnessMoves V R F P I d K H L)
    (p : choiceRun V R F P I d) (m : V.Map F V.omega D) : False := by
  obtain ⟨Y,r⟩ := V.cut H (push V.omega (push I (push F (V.env K))))
    (fun s => ∃ n i u, V.mem n (s 1) ∧ V.atPair (s 2) n i ∧ V.atPair (s 3) i u ∧
      V.atPair (s 4) u (s 0)) (by sets16410)
  have add : ∀ n α, V.mem n V.omega → V.mem α H →
      V.atPair K (V.app F (V.app I n)) α → V.mem α Y := by
    intro n α u v k
    have a := p.indices.2 _ u
    exact (r _).mpr ⟨v,n,_,_,u,a.2,(m.2 _ a.1).2,k⟩
  obtain ⟨_,a,b⟩ := h.initial
  obtain ⟨α,y,l⟩ := V.laws.foundation _ (nonempty_set (add _ _ V.laws.infinity.1.1 a b))
  obtain ⟨v,n,i,u,w,t,c,s⟩ := (r _).mp y
  rw [← map_at m c,← map_at p.indices t] at s
  obtain ⟨j,β,q,_,e,d,z⟩ := h.next p m w v s
  exact l β e (add j β q d z)


end IU13B2.Dyadic.InternalTree.Loom
