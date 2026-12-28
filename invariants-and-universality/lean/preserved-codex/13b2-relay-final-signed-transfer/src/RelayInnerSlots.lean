import RelayInnerEval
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

def oldSlot (V : ZFCModel.{0}) (A f R L a p u v : V.obj) :=
  ∃ q x i, V.mem q A ∧ V.mem q R ∧ V.atPair L q p ∧ V.mem x A ∧ V.mem i A ∧
    Bank13B2.Prefix V q a x ∧ V.atPair q a i ∧ V.atPair f x u ∧ V.atPair f i v

theorem old_slots (V : ZFCModel.{0}) (A U f R L a p : V.obj) :
    ∃ S, V.Rel U U S (oldSlot V A f R L a p) :=
  V.relate U U (push A (push f (push R (push L (push a (V.env p))))))
    (fun s => oldSlot V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold oldSlot Bank13B2.Prefix; int16410)

def namesOffered (V : ZFCModel.{0}) (U S F y : V.obj) :=
  ∃ u, V.mem u U ∧ V.mem u F ∧ ∃ v, V.mem v U ∧ V.atPair S u v ∧
    StepBelow V V.omega (C V) y (interpret V F v)

def innerOffer (V : ZFCModel.{0}) (H o U S F y : V.obj) :=
  ∀ X, V.mem X H → realPart V H o X →
    ∃ R, V.mem R H ∧ ∃ g, V.mem g H ∧ readRule V U F R g ∧
    ∃ u, V.mem u U ∧ V.mem u F ∧ ∃ v, V.mem v U ∧ V.atPair S u v ∧
    ∃ t, V.mem t R ∧ V.atPair g v t ∧ coupling V o X y t

theorem ciOffer : codesIn (fun V H r =>
    innerOffer V H (r 0) (r 1) (r 2) (r 3) (r 4)) :=
  ciAll (ciImp (ciRealPart 1 0) (ciSome (ciSome (ciAnd (ciReadRule 4 6 1 0)
    (ciBex 4 (ciAnd (ciMem 0 7) (ciBex 5 (ciAnd (ciEntry 7 1 0)
      (ciBex 3 (ciAnd (ciEntry 3 1 0) (ciCoupling 6 5 10 0)))))))))))

theorem ambient_offer (h : SetAlgebra V H) (p : allSubsets V H) (k : holdsImages V H)
    (w : V.mem V.omega H) (u : V.mem U H) (t : V.isTrans U) (a : namesOffered V U S F y) :
    innerOffer V H V.omega U S F y := by
  intro X x d
  obtain rfl := (real_unique h p w x d).symm
  obtain ⟨R,r,g,m,e⟩ := evaluation_in_hull h p k u t F
  obtain ⟨_,u₀,u₁,v,v₀,l,s⟩ := a
  have eq : V.app g v = interpret V F v := (interprets _ _ _).choose_spec _ _ _ e v₀
  exact ⟨R,r,g,m,(readRule_iff t).mpr e,_,u₀,u₁,v,v₀,l,_,(e.map.2 _ v₀).1,
    (e.map.2 _ v₀).2,coupling_full.mpr (eq.symm ▸ s)⟩

theorem inner_offer (h : Basis V H) (r : FirstTrace.Roster V H X P)
    (t : V.isTrans U) (i : V.mem y H) (a : innerOffer V H V.omega U S F y) :
    namesOffered V U S F y := by
  obtain ⟨_,r₀,_,_,z,_,u₀,u₁,v,v₀,l,y',m,b,c⟩ := a _ r.space (real_part r)
  have e := (readRule_iff t).mp z
  have eq : y' = interpret V F v := (map_at e.map b).symm.trans ((interprets _ _ _).choose_spec _ _ _ e v₀)
  exact ⟨_,u₀,u₁,v,v₀,l,eq ▸ (coupling_exact ⟨h,r.points⟩ i (h.transitive _ r₀ _ m)).mp c⟩

end IU13B2.Dyadic.InternalTree.Loom
