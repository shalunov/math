import IU13BPriorCofinal

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


theorem small_supports {A : V'.obj} (e : Inclusion V V') (it : Iteration V P L T D)
    (ct : Cut V P d J) (c : Count V' A) :
    ∃ S, Count V' S ∧ V'.sub S (e.j d) ∧
      ∀ p, V.mem p J → V'.mem (e.j p) A → ∀ i, support V p i → V'.mem (e.j i) S := by
  obtain ⟨S,s⟩ := V'.cut (e.j d) (push A (V'.env (e.j J)))
    (fun z => ∃ p, V'.mem p (z 1) ∧ V'.mem p (z 2) ∧ support V' p (z 0))
    (by unfold support; int16410)
  change ∀ i, V'.mem i S ↔ V'.mem i (e.j d) ∧
    ∃ p, V'.mem p A ∧ V'.mem p (e.j J) ∧ support V' p i at s
  obtain ⟨r,u⟩ := V'.relate A S (V'.env (e.j J))
    (fun z => V'.mem (z 0) (z 2) ∧ support V' (z 0) (z 1)) (by unfold support; int16410)
  change V'.Rel A S r (fun p i => V'.mem p (e.j J) ∧ support V' p i) at u
  refine ⟨S,?_,fun _ h => ((s _).mp h).1,?_⟩
  · apply cover_bound (r := r) (omegaInf V') c
    · intro i hi
      obtain ⟨_,p,m,b,t⟩ := (s _).mp hi
      exact ⟨p,m,(u.2 _ _ m hi).mpr ⟨b,t⟩⟩
    intro p mp B hb
    by_cases z : V'.mem p (e.j J)
    · obtain ⟨q,v,rfl⟩ := (e.members _ _).mp z
      obtain ⟨_,_,W,_,k,a⟩ := ((it.conditions _).mp ((ct _).mp v).1).1
      have cw := lift_bound e k
      rw [e.natural] at cw
      refine ZFCModel.trans (sub_bound (show V'.sub B (e.j W) from ?_)) cw
      intro i mi
      obtain ⟨ix,ip⟩ := (hb _).mp mi
      have pp := (u.2 _ _ mp ix).mp ip
      obtain ⟨l,b,h,rfl,_⟩ := Large.Emb.Eval.old_edge e pp.2.choose_spec
      exact (e.mem _ _).mpr (a _ ⟨_,h⟩)
    · refine ZFCModel.trans (sub_bound (show V'.sub B A from ?_)) c
      intro i mi
      obtain ⟨ix,ip⟩ := (hb _).mp mi
      exact (z ((u.2 _ _ mp ix).mp ip).1).elim
  intro p m h i hi
  obtain ⟨t,t'⟩ := hi
  exact (s _).mpr ⟨(e.mem _ _).mpr (((ct _).mp m).2 _ ⟨t,t'⟩),_,h,(e.mem _ _).mpr m,
    _,(e.graph _ _ _).mpr t'⟩

end IU13B1.Prior
