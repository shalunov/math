import RelayInternalNames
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

def finiteSlots {ι : Type} (s : Nat → ι) := ∃ L : List ι, ∀ i, s i ∈ L

theorem finiteSlots.map {ι κ : Type} {s : Nat → ι} (h : finiteSlots s) (f : ι → κ) :
    finiteSlots (f ∘ s) := by
  obtain ⟨L,m⟩ := h
  exact ⟨L.map f,fun _ => List.mem_map.mpr ⟨_,m _,rfl⟩⟩

theorem finiteSlots.two {ι : Type} {s : Nat → ι} (h : finiteSlots s) (x y : ι) :
    finiteSlots (putTest s x y) := by
  obtain ⟨L,m⟩ := h
  refine ⟨x :: y :: L,?_⟩
  intro i
  unfold putTest
  split <;> simp [m]

theorem graph_slots (r : GraphReader V) (π z x y : V.obj) :
    finiteSlots (putTest (readArgs V r π z) x y) := by
  apply finiteSlots.two
  let s := readArgs V r π z
  refine ⟨V.empty :: (List.range 24).map s,?_⟩
  intro i
  by_cases k : i < 24
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_range.mpr k,rfl⟩)
  have e : readArgs V r π z i = V.empty := by
    unfold readArgs
    split <;> first | rfl | omega
  exact List.mem_cons.mpr (.inl e)

def allChecked (M : Presentation O) (s r : Nat → V.obj) :=
  ∀ i, Checked V M.carrier (s i) (r i)

theorem finiteSlots.names (M : Presentation O) (m : finiteSlots r₀) :
    ∃ s, allChecked M r₀ s ∧ finiteSlots s := by
  choose label h using fun x => labels_total V M.carrier x
  exact ⟨_,fun _ => h _,m.map label⟩

def evaluated (M : Presentation O) (g : Generic O G) (φ : Formula) (s : Nat → V.obj) :=
  φ.holds (extension M g).mem
    (push (filterObj M g) (push (extension M g).omega ((checkInclusion M g).j ∘ s)))

theorem evaluated_iff (M : Presentation O) (g : Generic O G) (φ : Formula)
    {s : Nat → V.obj} (d : allChecked M r₀ s)
    (m : genericLabel V M.carrier N) (u : Checked V M.carrier V.omega a) :
    evaluated M g φ r₀ ↔ atVote M G (push N (push a s)) φ := by
  have e : g.name ∘ s = (checkInclusion M g).j ∘ r₀ := by
    funext i
    exact (check_eq M g (d i)).symm
  have t := satisfaction M g φ (push N (push a s))
  have z : g.name a = (extension M g).omega :=
    (check_eq M g u).symm.trans (checkInclusion M g).natural
  rw [on_push,on_push,e,label_interpretation M m g,z] at t
  exact t

end IU13B2.Dyadic.InternalTree.Loom
