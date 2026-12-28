import RiseRecode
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

def Tuned (V : ZFCModel.{0}) (T D d q x w : V.obj) :=
  ∃ u r z, V.atPair q x u ∧ Bank13B2.Prefix V d x r ∧ Construction.Row V T x r w ∧
    z = V.ordered w u ∧ Construction.Row V D x r z

theorem dTuned (V : ZFCModel.{0}) (T D d q x w : Nat) :
    V.D (fun s => Tuned V (s T) (s D) (s d) (s q) (s x) (s w)) := by
  unfold Tuned Bank13B2.Prefix
  repeat first | apply Construction.dRow | apply ZFCModel.D.atom | apply ZFCModel.D.orderedEq
               | apply ZFCModel.D.atPair | apply ZFCModel.D.iff | apply ZFCModel.D.both
               | apply ZFCModel.D.every | apply ZFCModel.D.some

theorem tune_step (sys : System V P L T D₀ φ₀ ψ₀) (i : V.mem q P)
    (g : graphCS V d) (m : V.mem x V.omegaTwo) (e : Recode V V.empty T D₀ p q x w)
    (all : ∀ y v, V.atPair d y v → V.mem y x → Tuned V T D₀ d q y v)
    (cover : ∀ y, support V q y → support V d y) : Tuned V T D₀ d q x w := by
  obtain ⟨u,b,_,_,qu,b₀,_,_,t,rfl,c⟩ := e
  obtain ⟨r,h⟩ := prefix_exists V d x
  have it := sys.iter
  have o := ord_mem V.laws.omegaTwo_spec.1.1 m
  have l := prefix_condition it i o b₀
  have n : V.mem r P := by
    apply allowed_prefix h o g _ it
    intro y v a k
    obtain ⟨_,_,_,_,r',t',_⟩ := all y v a k
    exact ⟨_,_,r',rfl,t'⟩
  have sub : below V D₀ r b := by
    intro y v a
    obtain ⟨e',s⟩ := (restrict_pair b₀ _ _).mp a
    obtain ⟨v',j⟩ := cover _ ⟨v,e'⟩
    obtain ⟨v₀,r',_,k,p',_,rfl,c'⟩ := all _ _ j s
    obtain rfl := ((it.conditions _).mp i).1.2.1 _ _ _ e' k
    exact ⟨v',(restrict_pair h _ _).mpr ⟨j,s⟩,.inr ⟨r',(Bank13B2.shorten h (o.1 _ s)).mpr p',c'⟩⟩
  obtain ⟨Q,E,site,law⟩ := cell_rules sys.secondCode (sys.cells _ m)
  have cut := restricted_site sys.base site m
  have l₀ := (cut _).mpr ⟨l,prefix_early b₀⟩
  have n₀ := (cut _).mpr ⟨n,prefix_early h⟩
  have rb := (site.2.2 _ _ n₀ l₀).mpr sub
  exact ⟨u,r,_,qu,h,law.1 _ _ _ l₀ n₀ rb t,rfl,law.2.1 _ _ _ _ l₀ n₀ rb c⟩

theorem tune (sys : System V P L T D₀ φ₀ ψ₀) (i : V.mem q P)
    (g : graphCS V d) (c : ∀ x, support V d x ↔ support V q x)
    (e : ∀ x w, V.atPair d x w → Recode V V.empty T D₀ p q x w) :
    ∀ x w, V.atPair d x w → Tuned V T D₀ d q x w := by
  obtain ⟨B,h⟩ := V.cut V.omegaTwo (push T (push D₀ (push d (V.env q))))
    (fun s => ∃ w, V.atPair (s 3) (s 0) w ∧ ¬Tuned V (s 1) (s 2) (s 3) (s 4) (s 0) w)
    (by apply ZFCModel.D.some; apply ZFCModel.D.both; apply ZFCModel.D.atPair
        apply ZFCModel.D.neg; apply dTuned)
  change ∀ x, V.mem x B ↔ V.mem x V.omegaTwo ∧ ∃ w, V.atPair d x w ∧ ¬Tuned V T D₀ d q x w at h
  intro x w r
  by_contra n
  obtain ⟨_,a,_,u⟩ := g.2.2
  have m := a _ (u x ⟨w,r⟩)
  obtain ⟨y,v,z⟩ := V.laws.foundation B (nonempty_set ((h _).mpr ⟨m,w,r,n⟩))
  obtain ⟨o,f,t,b⟩ := (h _).mp v
  refine b (tune_step sys i g o (e _ _ t) ?_ (fun j => (c j).mpr))
  intro j k l d'
  exact Classical.byContradiction fun no => z j d' ((h _).mpr ⟨a _ (u _ ⟨k,l⟩),k,l,no⟩)

end IU13B2.Dyadic.InternalTree.Rise
