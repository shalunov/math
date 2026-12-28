import RelayConesRoster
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

theorem StrongSection.filter (s : StrongSection V U H π l) (p : V.mem P H)
    (f : LocalFilter V P L U G) : LocalFilter V P L H G := by
  have t : V.sub H U := s.outer.transitive _ s.inner.inside
  have k (x) (m : x ∈ G) := s.inner.transitive _ p _ (f.inside _ m).2
  refine ⟨fun _ m => ⟨k _ m,(f.inside _ m).2⟩,f.inhabited,
    fun _ i _ a => f.weak _ i _ (t _ a),f.directed,?_⟩
  intro D i d
  obtain ⟨_,m,_,j⟩ := f.meets _ (t _ i) d
  exact ⟨_,m,k _ m,j⟩

theorem finite_case (u : FirstTrace.Fragment V U) (params : List V.obj)
    (h : ∀ x ∈ params, V.mem x U) :
    ∃ t, V.mem t U ∧ ∀ H, V.isTrans H → V.mem t H → ∀ x ∈ params, V.mem x H := by
  induction params with
  | nil => exact ⟨_,u.empty,fun _ _ _ _ i => (List.not_mem_nil i).elim⟩
  | cons x l ih =>
    obtain ⟨t,m,j⟩ := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    refine ⟨_,u.pair (h x List.mem_cons_self) m,?_⟩
    intro H r i y a
    rcases List.mem_cons.mp a with rfl|k
    · exact r _ i _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
    exact j _ r (r _ i _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _ k

theorem finiteProbe.inner {s : Fin 24 → V.obj}
    (p : finiteProbe V (belowLaws l) z x y β U Y P L B (readWindow s))
    (k : Count V U) (d : Grid V (s 4)) :
    ∃ H, StrongSection V U H (s 4) l ∧ V.mem P H ∧ V.mem L H ∧
      (∀ j, V.mem (s j) H) ∧ LocalFilter V P L H (SetOf V B) := by
  have h := p.pair.ground
  have enters (j : Fin 24) : V.mem (s j) U := by
    have q := p.enters j
    simpa [readWindow,j.isLt] using q
  have b := (basicLaws.section l h p.omega (enters 4) d
    (r₀ := requestSlots V P L (readWindow s))
    (fun _ i => p.axioms _ (List.mem_cons_of_mem _ i))).1
  obtain ⟨t,m,f⟩ := finite_case b (P :: L :: List.ofFn s) (by
    intro a i
    simp only [List.mem_cons,List.mem_ofFn] at i
    rcases i with rfl|rfl|⟨j,rfl⟩
    · exact p.pair.carrier
    · exact p.pair.order
    exact enters j)
  obtain ⟨H,w,q⟩ := localLaw.inside h p.omega
    (l := strongLaws l) (p.axioms _ List.mem_cons_self) m
  have i := f _ q.transitive w
  have u (j) := i (s j) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))
  have c : StrongSection V U H (s 4) l := ⟨k,b,q,d,u 4⟩
  have a := i P List.mem_cons_self
  exact ⟨_,c,a,i _ (List.mem_cons_of_mem _ List.mem_cons_self),u,c.filter a p.pair.generic⟩

end IU13B2.Dyadic.InternalTree.Loom
