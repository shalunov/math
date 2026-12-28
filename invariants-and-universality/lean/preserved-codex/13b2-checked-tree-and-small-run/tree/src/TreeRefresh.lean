import TreeIdentify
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

theorem next_coord (u : V.mem a V.omegaTwo) : V.mem (V.succ a) V.omegaTwo := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 u
  have t : V.Ordinal (V.succ a) := by
    refine ⟨?_,?_,?_⟩
    · intro x h y e
      apply (V.mem_succ _ _).mpr
      rcases (V.mem_succ _ _).mp h with m|rfl
      · exact .inl (o.1 _ m _ e)
      exact .inl e
    · intro x h
      rcases (V.mem_succ _ _).mp h with m|rfl
      · exact o.2.1 _ m
      exact o.1
    intro x y h k
    rcases (V.mem_succ _ _).mp h with m|rfl <;> rcases (V.mem_succ _ _).mp k with n|rfl
    · exact o.2.2 _ _ m n
    · exact .inr (.inl m)
    · exact .inr (.inr n)
    exact .inl rfl
  obtain ⟨b,h,k⟩ := ZFCModel.larger (two_inf V) u
  refine (V.ord_compare t V.laws.omegaTwo_spec.1.1).resolve_left ?_
  intro s
  rcases (V.mem_succ _ _).mp (s _ h) with d|rfl
  · exact not_self (o.1 _ d _ k)
  exact not_self k

structure System (V : ZFCModel.{0}) (P L T D : V.obj) (φ ψ : Formula) : Prop where
  firstCode : Describes Condition φ
  secondCode : Describes Graph ψ
  cells : Run V φ ψ V.omegaTwo V.omega V.empty V.omegaTwo T D
  base : Site V V.omegaTwo V.omega V.omegaTwo T D P L
  iter : Iteration V P L T D

theorem system (V : ZFCModel.{0}) : ∃ P L T D φ ψ, System V P L T D φ ψ := by
  obtain ⟨_,_,_,_,_,_,i,j,f,s,it⟩ := iteration V
  exact ⟨_,_,_,_,_,_,i,j,f,s,it⟩

variable (σ₀ : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo) (c : Cut V P a Q)

include ha in
theorem refresh :
    let ord := Cross.cut_order σ₀.iter.orderOn c
    let Z := Cross.graph ord
    ∃ N R, (∀ T' D', Cross.LocalTables Z a N R T' D' →
        Cross.Stage.Slice V Q a T D₀ T' D') ∧
      ∀ {G : Set V.obj} (g : Generic (Cross.internalOrder ord) G) (A : Stock (extension Z g)),
        ∃ W : Presentation (tripleOrder A), g.name N = W.carrier ∧ g.name R = W.edges := by
  intro ord Z
  obtain ⟨X,E,N,R,s,h,n,r,d⟩ := σ₀.cells _ ha
  have b := restricted_site σ₀.base s ha
  have eq := V.laws.ext X Q (fun p => (b p).trans (c p).symm)
  subst X
  have z (p q) : V.atPair E p q ↔ Refines (Cross.internalOrder ord) p q := by
    constructor
    · intro l
      obtain ⟨i,j⟩ := h.2.1 _ _ l
      exact ⟨i,j,(σ₀.base.2.2 _ _ ((c _).mp i).1 ((c _).mp j).1).mpr ((s.2.2 _ _ i j).mp l)⟩
    rintro ⟨i,j,l⟩
    exact (s.2.2 _ _ i j).mpr ((σ₀.base.2.2 _ _ ((c _).mp i).1 ((c _).mp j).1).mp l)
  let B : Presentation (Cross.internalOrder ord) := ⟨Q,E,fun _ => Iff.rfl,z⟩
  refine ⟨N,R,?_,fun g A => grouped B Z g σ₀.firstCode σ₀.secondCode n r A⟩
  intro T' D' l
  obtain ⟨u,v⟩ := sliced B Z l d
  exact ⟨fun p v _ => u p v,fun p i j _ => v p i j⟩
end Construction

end IU13B2.Dyadic.InternalTree
