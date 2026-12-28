import RelayObserveFetch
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

def nestedInclusion (e : Inclusion V E) (h : Inclusion E W₀) : Inclusion V W₀ where
  j x := h.j (e.j x)
  inj _ _ m := e.inj _ _ (h.inj _ _ m)
  members a t := by
    rw [h.members]
    constructor
    · rintro ⟨z,i,rfl⟩
      obtain ⟨x,m,rfl⟩ := (e.members _ _).mp i
      exact ⟨x,m,rfl⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨_,(e.mem _ _).mpr m,rfl⟩

theorem read_inverse (it : Iteration V P L T D₀)
    (z : readsSlots it (slotRequest true) x q) (d : V.atPair q j u) (l : Cut V P j Q)
    (M : Presentation (internalOrder (cut_order it.orderOn l)))
    (g : Generic (internalOrder (cut_order it.orderOn l)) G)
    (N : Presentation O) (h : Generic O (segment V G R))
    (pre : Cut V M.carrier a R)
    {O₁ O₂ : IU11121.Forcing.Order (extension N h).toSets}
    (B : Presentation O₁) (b : Generic O₁ (imageFilter (checkInclusion N h) G))
    (C' : Presentation O₂) {Y : Set (extension N h).obj} (r : Generic O₂ Y)
    {X f p i w T' D' : (extension N h).obj}
    (toB : reveals (extension N h) Y (imageFilter (checkInclusion N h) G))
    (toY : reveals (extension N h) (imageFilter (checkInclusion N h) G) Y)
    {W : Stock (extension C' r)} {W' : Stock (extension B b)}
    (t : DyadicTables T' D' i C' r W)
    (s : DyadicTables ((checkInclusion N h).j T) ((checkInclusion N h).j D₀) ((checkInclusion N h).j j) B b W')
    (p₀ : graphCS (extension N h) p) (i₀ : (extension N h).Ordinal i)
    (e₀ : (extension N h).atPair p i w) (pr : permitted (extension N h) T' i Y w)
    (clock : (extension N h).atPair f i ((checkInclusion N h).j j))
    (one : ∀ y, (extension N h).atPair f y ((checkInclusion N h).j j) → y = i)
    (cut : Cut (extension N h) X i C'.carrier)
    (y : (checkInclusion M g).j V.omegaTwo = (extension M g).omegaTwo)
    (y₀ : (checkInclusion N h).j V.omegaTwo = (extension N h).omegaTwo)
    (key : g.name x = (extension M g).ordered (filterObj M g) ((checkInclusion M g).j (V.ordered a τ)))
    (data : h.name τ = packets (extension N h) X f p)
    (eq : Y = recoverAt C' B f i b) :
    let e := checkInclusion B b
    ∃ A, Visible e A Y ∧ interpret (extension B b) A (e.j w) = b.name ((checkInclusion N h).j u) := by
  intro e
  let K := extension N h
  let E := extension M g
  let m := checkInclusion M g
  let v := checkInclusion N h
  obtain ⟨ι,_,co,val,fil,ft⟩ := through_label M g N h pre B b τ
  obtain ⟨H,A,n,sub,c,k,vis,b₀,n₀⟩ := recovered_name C' r B b cut i₀ eq toB toY t s pr
  obtain ⟨n',n₁,rfl⟩ := original_permitted v b₀
  have ft' : fetchParam true E (filterObj M g) (m.j (V.ordered a τ))
      (packets E (ι.j (e.j X)) (ι.j (e.j f)) (ι.j (e.j p))) := by
    rw [data,packet_image,packet_image] at ft
    exact ft
  have cj := c.image ι
  rw [fil] at cj
  have clock' : E.atPair (ι.j (e.j f)) (ι.j (e.j i)) (m.j j) := by
    rw [←co j]
    exact (ι.graph _ _ _).mpr ((e.graph _ _ _).mpr clock)
  have inv (y) (r₀ : E.atPair (ι.j (e.j f)) y (m.j j)) : y = ι.j (e.j i) := by
    rw [←co j] at r₀
    obtain ⟨a₀,v₀,r₁,rfl,t₁⟩ := old_entries ι r₀
    obtain rfl := ι.inj _ _ t₁
    obtain ⟨a₁,v₁,r₂,rfl,t₂⟩ := old_entries e r₁
    obtain rfl := e.inj _ _ t₂
    exact congrArg ι.j (congrArg e.j (one _ r₂))
  have gr := lift_support (nestedInclusion e ι) (by
    change ι.j (e.j K.omegaTwo) = E.omegaTwo
    rw [← y₀]; exact (co _).trans y) p₀
  have name := (interpret_lift ι A (e.j w)).symm.trans ((congrArg ι.j n₀).trans (val n'))
  have use := request_output it z d l M g key ft' clock'
    ((ι.graph _ _ _).mpr ((e.graph _ _ _).mpr e₀)) (sub_image_of ι sub) cj
    (ordinal_up ι (ordinal_up e i₀)) inv gr ⟨n',n₁,(readsBefore.only (cut_image ι k)).mpr name⟩
  exact ⟨_,vis,ι.inj _ _ ((interpret_lift ι _ _).trans
    (((readsBefore.only (cut_image ι k)).mp use).trans (val u).symm))⟩

end IU13B2.Dyadic.InternalTree.Loom
