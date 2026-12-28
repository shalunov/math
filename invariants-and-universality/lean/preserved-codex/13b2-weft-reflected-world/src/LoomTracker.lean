import LoomBefore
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

def Tracker (V : ZFCModel.{0}) (f P b π d r X Y v n K g : V.obj) :=
  BorelC V K ∧ BorelMap V g ∧ ∃ l, Registers V f P b l ∧
    ∀ t, V.mem t (C V) →
    (V.mem t K ↔ OnTrace V π d r X Y n (SetOf V (V.app l t))) ∧
    ∀ i, V.mem i V.omega → (V.mem i (V.app g t) ↔ Scan V π v (SetOf V (V.app l t)) i)

theorem tracker (w : Openings V f P) (m : V.Map b V.omega A) (a : V.mem d (C V))
    (π r X Y v n : V.obj) : ∃ K g, Tracker V f P b π d r X Y v n K g := by
  obtain ⟨l,j⟩ := register m w
  obtain ⟨K,k,y⟩ := pull_event j.1 (event_trace π r X Y n a)
  obtain ⟨g,t,u⟩ := scanner V π v
  obtain ⟨s,z,e⟩ := compose j.1 (borel_map t)
  refine ⟨K,s,k,z,l,j,fun _ i => ⟨y _ i,?_⟩⟩
  rw [e _ i]
  exact u _ (j.1.1.2 _ i).1

variable {Z : V.obj} {forms : List Formula}

theorem tracked (M : Presentation (tripleOrder W))
    (w : Setup M H A U F S b π τ d r v X Y Z forms)
    (m : V.mem n V.omega) (l : V.app b n = p) (z : Generic (tripleOrder W) G)
    {f t K g : (extension M z).obj}
    (t₀ : (extension M z).mem t (C (extension M z)))
    (w₀ : Decides V (checkInclusion M z) M.carrier f t G)
    (a : let j := checkInclusion M z
         Tracker (extension M z) f (j.j M.carrier) (j.j b) (j.j π) (j.j d) (j.j r)
           (j.j X) (j.j Y) (j.j v) (j.j n) K g) :
    let E := extension M z
    (E.mem t K ↔ p ∈ G ∧ Hits V M.carrier M.edges A G) ∧
      (E.mem t K → E.mem (z.name τ) (C E) → z.name τ = E.app g t) := by
  intro E
  let j := checkInclusion M z
  obtain ⟨_,B,L,h,u⟩ := a
  obtain ⟨k,s⟩ := u _ t₀
  have i := register_transport w.read.domain h t₀ w₀
  have y : n ∈ Stream V b G ↔ p ∈ G := ⟨fun x => l ▸ x.2,fun x => ⟨m,l.symm ▸ x⟩⟩
  have eq := k.trans (and_congr ((i.member _).trans y)
    (i.pass.trans (true_test w.read w.masks w.old w.tests z)))
  refine ⟨eq,?_⟩
  intro x a₀
  have c := w.read.digit z ((w.read.test _).mpr (eq.mp x).2)
  apply E.laws.ext
  intro b₀
  by_cases r₀ : E.mem b₀ E.omega
  · obtain ⟨_,k₀,rfl⟩ := (digit j _).mp r₀
    exact (c _ k₀).trans ((i.scan _).symm.trans (s _ r₀).symm)
  exact iff_of_false (fun z₀ => r₀ ((E.laws.power_spec _ _).mp a₀ _ z₀))
    (fun z₀ => r₀ ((E.laws.power_spec _ _).mp (B.1.2 _ t₀).1 _ z₀))

end IU13B2.Dyadic.InternalTree.Loom
