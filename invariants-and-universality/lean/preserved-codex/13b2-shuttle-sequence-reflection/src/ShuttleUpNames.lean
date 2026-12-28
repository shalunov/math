import ShuttlePresented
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

variable {O' : IU11121.Forcing.Order E.toSets} {G' : Set E.obj}
variable {M : Presentation O} {M' : Presentation O'} {j₀ : Cross.Elementary V E}

theorem SameOrder.name_types (d : SameOrder M M' j₀) (g : Generic O' G')
    (s : Nat → V.obj) (φ : Formula) :
    φ.holds (extension M (d.project g)).mem ((d.project g).name ∘ s) ↔
    φ.holds (extension M' g).mem (g.name ∘ (j₀.j ∘ s)) := by
  obtain ⟨θ,w⟩ := interpretationF φ 0 1 (fun i => i+2)
  have t (p) : Interpret V M.edges s φ p ↔ Interpret E M'.edges (j₀.j ∘ s) φ (j₀.j p) := by
    have r := j₀.elementary θ (push M.edges (push p s))
    rw [w,w] at r
    rw [←d.edges]
    exact r
  refine (satisfaction M (d.project g) φ s).trans (Iff.trans ?_
    (satisfaction M' g φ (j₀.j ∘ s)).symm)
  constructor
  · rintro ⟨p,v,k⟩
    exact ⟨_,v,(t _).mp k⟩
  rintro ⟨q,v,k⟩
  obtain ⟨x,_,rfl⟩ := d.all _ ((M'.valid _).mpr (g.valid _ v))
  exact ⟨x,v,(t x).mpr k⟩

theorem SameOrder.quotient (d : SameOrder M M' j₀) (g : Generic O' G') :
    let y := d.project g
    let K := extension M y
    let W := extension M' g
    ∃ i : K.obj → W.obj, (∀ x, i (y.name x) = g.name (j₀.j x)) ∧
      (∀ φ : Formula, ∀ s, φ.holds K.mem s ↔ φ.holds W.mem (i ∘ s)) ∧
      (∀ x, i ((checkInclusion M y).j x) = (checkInclusion M' g).j (j₀.j x)) ∧
      i (filterObj M y) = filterObj M' g := by
  intro y K W
  let i : K.obj → W.obj := fun x => g.name (j₀.j (as_name y x).choose)
  have t (x) : i (y.name x) = g.name (j₀.j x) :=
    (d.name_types g (push (as_name y (y.name x)).choose (V.env x)) (.eq 0 1)).mp
      (as_name y (y.name x)).choose_spec
  refine ⟨i,t,?_,?_,?_⟩
  · intro φ s
    obtain ⟨a,rfl⟩ := as_env y s
    have e : i ∘ y.name ∘ a = g.name ∘ (j₀.j ∘ a) := funext fun n => t _
    erw [e]
    exact d.name_types g a φ
  · intro x
    obtain ⟨u,h⟩ := labels_total V M.carrier x
    obtain ⟨θ,w⟩ := checkedF 0 1 2
    have r := j₀.elementary θ (push M.carrier (push x (V.env u)))
    rw [w,w] at r
    have a : Checked E M'.carrier (j₀.j x) (j₀.j u) := by
      rw [←d.carrier]
      exact r.mp h
    exact (congrArg i (check_eq M y h)).trans ((t u).trans (check_eq M' g a).symm)
  obtain ⟨N,b⟩ := generic_label V M.carrier
  have k : Uniform (fun E s => genericLabel E (s 0) (s 1)) := by
    unfold genericLabel
    repeat first | apply checkedF | apply SyntaxAll.entryF | apply con | apply memF | apply toF | apply exF | apply allF
  obtain ⟨θ,w⟩ := k
  have r := j₀.elementary θ (push M.carrier (V.env N))
  rw [w,w] at r
  have a : genericLabel E M'.carrier (j₀.j N) := by
    rw [←d.carrier]
    exact r.mp b
  erw [←label_interpretation M b y,t,label_interpretation M' a g]

end IU13B2.Dyadic.InternalTree.Loom
