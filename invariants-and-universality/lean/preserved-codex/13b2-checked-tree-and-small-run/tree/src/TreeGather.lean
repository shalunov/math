import TreeRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension SyntaxAll
namespace Construction
variable {φ₀ ψ₀ : Formula} {Ω o h M T' D' A' : V.obj}

def Gather (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b a F u v t : V.obj) :=
  ∃ x p z i T D, V.mem x a ∧ i = V.ordered x z ∧ t = V.ordered p i ∧
    V.atPair F T D ∧ Block V φ ψ Ω o b x T D ∧
    ((u = v ∧ V.mem t T) ∨ (u ≠ v ∧ V.mem t D))

theorem dGather (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b a F u v t : Nat) :
    V.D (fun s => Gather V φ ψ (s Ω) (s o) (s b) (s a) (s F) (s u) (s v) (s t)) := by
  unfold Gather Ne
  repeat first | apply dBlock | apply D.orderedEq | apply D.both | apply D.some
               | apply D.either | apply D.atPair | apply D.atom | apply D.equal | apply D.neg

theorem gather (V : ZFCModel.{0}) (φ ψ : Formula) (Ω o b a F u v : V.obj) :
    ∃ H, ∀ t, V.mem t H ↔ Gather V φ ψ Ω o b a F u v t := by
  let e := push Ω (push o (push b (push a (push F (push u (V.env v))))))
  obtain ⟨H,d⟩ := V.cut (V.sUnion (Cross.children V F)) e _ (dGather V φ ψ 1 2 3 4 5 6 7 0)
  refine ⟨H,fun t => (d t).trans ⟨And.right,fun c => ⟨?_,c⟩⟩⟩
  change Gather V φ ψ Ω o b a F u v t at c
  obtain ⟨_,_,_,_,_,_,_,_,_,w,_,k⟩ := c
  apply (V.laws.union_spec _ _).mpr
  exact k.elim (fun j => ⟨_,Cross.child_mem w,j.2⟩) (fun j => ⟨_,second_bound w,j.2⟩)

theorem gathered (l : V.Ordinal a)
    (t : ∀ z, V.mem z X ↔ Gather V φ₀ ψ₀ Ω o b a F u v z)
    (m : V.mem x a) (w : V.atPair F T D₀) (s : Block V φ₀ ψ₀ Ω o b x T D₀)
    (p z : V.obj) :
    Row V X x p z ↔ (u = v ∧ Row V T x p z) ∨ (u ≠ v ∧ Row V D₀ x p z) := by
  constructor
  · intro r
    obtain ⟨y,q,j,_,_,_,_,rfl,e,_,c,k⟩ := (t _).mp r
    obtain ⟨rfl,d⟩ := ordered_inj (M := V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) d
    have h := agree (ord_mem l m) c s
    exact k.imp (fun i => ⟨i.1,(h.1 _ _).mp i.2⟩) (fun i => ⟨i.1,(h.2 _ _).mp i.2⟩)
  intro r
  exact (t _).mpr ⟨_,_,_,_,_,_,m,rfl,rfl,w,s,r⟩

theorem assemble (l : V.Ordinal a)
    (m : ∀ x, V.mem x a → ∃ T D, Block V φ₀ ψ₀ Ω o b x T D) :
    ∃ T D, Run V φ₀ ψ₀ Ω o b a T D := by
  obtain ⟨F,j⟩ := collect m
  obtain ⟨X,t⟩ := gather V φ₀ ψ₀ Ω o b a F a a
  obtain ⟨Y,d⟩ := gather V φ₀ ψ₀ Ω o b a F (V.succ a) V.empty
  have all {x T D} (h : V.mem x a) (n : Block V φ₀ ψ₀ Ω o b x T D) :
      Common V x T D X Y := by
    obtain ⟨_,_,w,s⟩ := j _ h
    have k := agree (ord_mem l h) n s
    constructor
    · intro p v
      rw [gathered l t h w s]
      exact (k.1 _ _).trans (by simp)
    intro p v
    rw [gathered l d h w s]
    exact (k.2 _ _).trans (by simp [V.succ_ne a])
  refine ⟨X,Y,?_⟩
  intro x h
  obtain ⟨_,_,r⟩ := m _ h
  exact cell_move r.2 (fun y v => all (l.1 _ h _ v) (restrict_run (ord_mem l h) r.1 v))
    (all h r)
end Construction

end IU13B2.Dyadic.InternalTree
