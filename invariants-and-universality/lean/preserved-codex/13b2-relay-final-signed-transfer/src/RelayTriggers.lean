import RelayUniformStage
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

def trigger (V : ZFCModel.{0}) (A U R L a f F T K p y : V.obj) :=
  ∃ Y g N, graphEvaluation V U F Y g ∧ slotMarks V A R a f F g T N ∧
    ∃ q v, V.atPair N q v ∧ V.atPair L q p ∧ V.atPair K y v

theorem trigger_fo (A U R L a f F T K p y : Nat) :
    Uniform (fun V s => trigger V (s A) (s U) (s R) (s L) (s a) (s f) (s F)
      (s T) (s K) (s p) (s y)) := by
  unfold trigger
  repeat first | apply ge_fo | apply marks_fo | apply SyntaxAll.entryF | apply con | apply exF

theorem trigger_iff (c : Collapse V H A U f forms)
    (m : Visible e G₀ (ownFilter V A f G)) (p₀ : V.mem p A) (p₁ : V.mem p R)
    {W : Stock E} (M : Presentation (tripleOrder W))
    {F : Set E.obj} (g : Generic (tripleOrder W) F) :
    p ∈ raisedFilter V A R L a G E (localValue e G₀ f) F ↔
      ∃ y ∈ F, trigger E (e.j A) (e.j U) (e.j R) (e.j L) (e.j a) (e.j f)
        G₀ M.carrier M.edges (e.j p) y := by
  have u := trans_image e c.transitive
  have v : ∀ y ∈ F, E.mem y M.carrier := fun _ h => (M.valid _).mpr (g.valid _ h)
  constructor
  · rintro ⟨_,_,q,i,j⟩
    obtain ⟨Y,h,d⟩ := Read.evaluate u G₀
    obtain ⟨N,n⟩ := marks_exist E (e.j A) (e.j R) (e.j a) (e.j f) G₀ h M.carrier
    obtain ⟨y,l,b⟩ := (mark_image c m d n v _).mpr ⟨q,i,rfl⟩
    exact ⟨_,l,Y,h,N,(ge_iff u).mpr d,n,_,_,b,(e.graph _ _ _).mpr j,(M.edge _ _).mpr (self (g.valid _ l))⟩
  rintro ⟨_,k,_,_,_,d,n,q,y,b,l,i⟩
  obtain ⟨_,t,rfl⟩ := (mark_image c m ((ge_iff u).mp d) n v q).mp
    ⟨_,g.weaker _ k _ ((M.edge _ _).mp i),b⟩
  exact ⟨p₀,p₁,_,t,(e.graph _ _ _).mp l⟩

end IU13B2.Dyadic.InternalTree.Loom
