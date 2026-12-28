import RelaySourceWhole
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

def tableCode (V : ZFCModel.{0}) (P Q L f i T : V.obj) :=
  ∃ X B F A, Checked V Q P X ∧ genericLabel V Q B ∧ Checked V Q f F ∧ Checked V Q i A ∧
    ∀ p q, V.atPair T p q ↔ V.mem p P ∧ V.mem q Q ∧
      responseRow V (recorded_fo 0 1 2 3 4).choose X B F A Q L p q

theorem dTableCode (V : ZFCModel.{0}) (P Q L f i T : Nat) :
    V.D (fun s => tableCode V (s P) (s Q) (s L) (s f) (s i) (s T)) := by
  unfold tableCode
  repeat first | apply dChecked | apply dGenericLabel | apply dResponseRow | apply D.atPair | apply D.atom | apply D.both | apply D.some | apply D.every | apply D.iff

theorem table_exists (V : ZFCModel.{0}) (P Q L f i : V.obj) :
    ∃ T, tableCode V P Q L f i T := by
  obtain ⟨X,x⟩ := labels_total V Q P
  obtain ⟨F,l⟩ := labels_total V Q f
  obtain ⟨A,t⟩ := labels_total V Q i
  obtain ⟨B,u⟩ := generic_label V Q
  let θ := (recorded_fo 0 1 2 3 4).choose
  obtain ⟨R,r⟩ := V.relate P Q
    (push X (push B (push F (push A (push Q (V.env L))))))
    (fun s => responseRow V θ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by apply dResponseRow)
  change V.Rel P Q R (responseRow V θ X B F A Q L) at r
  refine ⟨R,X,B,F,A,x,u,l,t,?_⟩
  intro p q
  constructor
  · intro b
    obtain ⟨_,_,a,c,e⟩ := r.1 _ b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨a,c,(r.2 _ _ a c).mp b⟩
  rintro ⟨a,c,e⟩
  exact (r.2 _ _ a c).mpr e

theorem tableCode.hit (m : tableCode V M.carrier M'.carrier M'.edges f i T)
    (b : Generic O' I) : projectedHit V T I = recoverAt M M' f i b := by
  obtain ⟨X,B,F,A,x,u,l,t,r⟩ := m
  let θ := (recorded_fo 0 1 2 3 4).choose
  let E := extension M' b
  let e := checkInclusion M' b
  ext p
  have step (v) (k : Checked V M'.carrier p v) :
      recorded E (e.j M.carrier) (filterObj M' b) (e.j f) (e.j i) (e.j p) ↔
        ∃ q ∈ I, Interpret V M'.edges (push X (push B (push F (push A (V.env v))))) θ q := by
    rw [show e.j M.carrier = b.name X from check_eq M' b x,←label_interpretation M' u b,
      show e.j f = b.name F from check_eq M' b l,show e.j i = b.name A from check_eq M' b t,
      show e.j p = b.name v from check_eq M' b k]
    let s := push X (push B (push F (push A (V.env v))))
    exact ((recorded_fo 0 1 2 3 4).choose_spec E (b.name ∘ s)).symm.trans (satisfaction M' b θ s)
  constructor
  · rintro ⟨q,y,j⟩
    obtain ⟨a,_,v,k,w⟩ := (r _ _).mp j
    exact ⟨a,(step _ k).mpr ⟨q,y,w⟩⟩
  rintro ⟨a,s⟩
  obtain ⟨v,k⟩ := labels_total V M'.carrier p
  obtain ⟨q,y,j⟩ := (step v k).mp s
  exact ⟨q,y,(r _ _).mpr ⟨a,(M'.valid _).mpr (b.valid _ y),_,k,j⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
