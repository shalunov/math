import RelayRecordWitness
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

theorem record_indicates (M : Presentation O) (M' : Presentation O') (f a : V.obj) :
    ∃ R, indicates M M' (recoverAt M M' f a) R := by
  obtain ⟨X,x⟩ := labels_total V M'.carrier M.carrier
  obtain ⟨F,l⟩ := labels_total V M'.carrier f
  obtain ⟨A,t⟩ := labels_total V M'.carrier a
  obtain ⟨B,u⟩ := generic_label V M'.carrier
  obtain ⟨θ,d⟩ := recorded_fo 0 1 2 3 4
  obtain ⟨R,r⟩ := V.relate M.carrier M'.carrier
    (push X (push B (push F (push A (push M'.carrier (V.env M'.edges))))))
    (fun s => responseRow V θ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by apply dResponseRow)
  change V.Rel M.carrier M'.carrier R (responseRow V θ X B F A M'.carrier M'.edges) at r
  refine ⟨R,?_⟩
  intro I b p h
  let E := extension M' b
  let e := checkInclusion M' b
  have step (v) (k : Checked V M'.carrier p v) :
      recorded E (e.j M.carrier) (filterObj M' b) (e.j f) (e.j a) (e.j p) ↔
        ∃ q ∈ I, Interpret V M'.edges (push X (push B (push F (push A (V.env v))))) θ q := by
    rw [show e.j M.carrier = b.name X from check_eq M' b x,←label_interpretation M' u b,
      show e.j f = b.name F from check_eq M' b l,show e.j a = b.name A from check_eq M' b t,
      show e.j p = b.name v from check_eq M' b k]
    let s := push X (push B (push F (push A (V.env v))))
    exact (d E (b.name ∘ s)).symm.trans (satisfaction M' b θ s)
  constructor
  · rintro ⟨_,s⟩
    obtain ⟨v,k⟩ := labels_total V M'.carrier p
    obtain ⟨q,i,z⟩ := (step v k).mp s
    exact ⟨q,i,(r.2 _ _ h ((M'.valid _).mpr (b.valid _ i))).mpr ⟨_,k,z⟩⟩
  rintro ⟨q,i,z⟩
  obtain ⟨v,k,j⟩ := (r.2 _ _ h ((M'.valid _).mpr (b.valid _ i))).mp z
  exact ⟨h,(step _ k).mpr ⟨q,i,j⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
