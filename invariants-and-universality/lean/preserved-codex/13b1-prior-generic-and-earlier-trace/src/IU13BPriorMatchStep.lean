import IU13BPriorTranslateEntry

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

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


variable {Z₂ : Set (s₀.world g).obj}
  (z₂ : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car)) Z₂)

variable {Z' : Set (s₀.world g).obj} (z' : Generic (tripleOrder stock) Z')
variable {V₀ ρ₀ : (s₀.world g).obj}
  (cv : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (lk : Link s₀ g stock V₀ ρ₀)

variable {a' P' L' T' D' Q' R' X₀ Y₃ U₃ H₃ p₃ q₃ : V'.obj}
    {G' G₃ : Set V'.obj}
    (s₃ : Cross.Stage V' P' L' T' D' Q' R' a')
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃)
    (stock₃ : Stock (s₃.world g₃))
    (mt₃ : Mounted s₃ X₀ Y₃ U₃ H₃)
    (l' : Inclusion (s₀.world g) (s₃.world g₃)) (ont : Function.Surjective l'.j)
    (N : Presentation (tripleOrder stock)) (N' : Presentation (tripleOrder stock₃))
variable {G₁ : Set V.obj}


variable (base : Inclusion V V') {μ' τ' : V'.obj}
    (co : ∀ x, l'.j ((checkInclusion s₀.site (s₀.before g)).j x) =
      (checkInclusion s₃.site (s₃.before g₃)).j (base.j x))
    (fl : l'.j (filterObj s₀.site (s₀.before g)) = (s₃.before g₃).name μ')

def MatchCut {Ω₃ : IU11121.Forcing.Order V'.toSets} (base : Inclusion V V')
    (M : Presentation Ω) (h : Generic Ω G) (M₃ : Presentation Ω₃)
    (h₃ : Generic Ω₃ G₃) (μ' : V'.obj) :=
  ∃ l : Inclusion (extension M h) (extension M₃ h₃),
    Function.Surjective l.j ∧
    (∀ x, l.j ((checkInclusion M h).j x) = (checkInclusion M₃ h₃).j (base.j x)) ∧
    l.j (filterObj M h) = h₃.name μ'

include mt mt₃ co fl in
theorem match_step [Countable V'.obj] (h : Generic (internalOrder s₀.it.orderOn) G₁)
    (cp : Coupled s₀ g stock s₃ g₃ stock₃ l' N N' h g₃)
    (out : let E := Later s₃ g₃
           let e := checkInclusion (nextSite s₃) (s₃.after g₃)
           ∀ x, (s₃.after g₃).mem x ((s₃.after g₃).name τ') ↔ E.mem x (e.j (base.j R)) ∧
            Ticket E (filterObj (nextSite s₃) (s₃.after g₃)) E.omega (e.j a')
              (e.j (base.j a)) (e.j μ') x) :
    MatchCut base (nextSite s₀) (s₀.after h) (nextSite s₃) (s₃.after g₃) τ' := by
  let e := checkInclusion (nextSite s₃) (s₃.after g₃)
  let b := compose base e
  obtain ⟨_,lift'⟩ := from_coupling s₀ g stock s₃ g₃ stock₃ mt₃ l' N N' h cp
  obtain ⟨_,_,_,_,_,i,j,k,_,_,_,_,so,cb,_,_,u,v,_⟩ := cp
  have m (x) := (congrArg k.j (u x).symm).trans
    ((cb _).trans ((congrArg j.j (co x)).trans (v _)))
  refine ⟨k,so,m,(carry_names base (nextSite s₀) (s₀.after h)
    (nextSite s₃) (s₃.after g₃) k m ?_).1⟩
  obtain ⟨_,_,ini,r,vis,slot⟩ :=
    translate_entry s₀ g stock s₃ g₃ stock₃ mt₃ l' base co fl
  have iff' (x) (mx : V.mem x R) :
      Ticket (Later s₃ g₃) (filterObj (nextSite s₃) (s₃.after g₃)) (Later s₃ g₃).omega
        (e.j a') (b.j a) (e.j μ') (b.j x) ↔ x ∈ G₁ := by
    refine (ticket_iff b ini r vis).trans (Iff.trans ?_ (lift' x mx).symm)
    refine exists_congr fun q => and_congr_right fun z => and_congr_right fun pr =>
      forall_congr' fun y => imp_congr_right fun hy => ?_
    exact slot y (eligible s₀ g stock mt ((s₀.right _).mp mx).1 pr z hy)
  intro y
  refine (out _).trans ?_
  constructor
  · rintro ⟨m',tk⟩
    obtain ⟨x,mx,rfl⟩ := (b.members R _).mp m'
    exact ⟨_,⟨x,⟨(iff' x mx).mp tk,mx⟩,rfl⟩,rfl⟩
  rintro ⟨_,⟨x,⟨gx,mx⟩,rfl⟩,rfl⟩
  exact ⟨(b.mem _ _).mpr mx,(iff' x mx).mpr gx⟩

end IU13B1.Prior
