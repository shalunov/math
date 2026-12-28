import IU13BPriorFeed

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

noncomputable abbrev Later (s₀ : Cross.Stage V P L T D Q R a)
    {G' : Set V.obj} (g' : Generic (internalOrder s₀.it.orderOn) G') :=
  extension (Cross.graph (cut_order s₀.it.orderOn s₀.right))
    (segment_generic s₀.it s₀.next s₀.right g')

def Coupled (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g)) (s₃ : Cross.Stage V' P' L' T' D' Q' R' a')
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃) (stock₃ : Stock (s₃.world g₃))
    (l' : Inclusion (s₀.world g) (s₃.world g₃))
    (N : Presentation (tripleOrder stock)) (N' : Presentation (tripleOrder stock₃))
    (h : Generic (internalOrder s₀.it.orderOn) G₁)
    (h' : Generic (internalOrder s₃.it.orderOn) G') :=
  ∃ Z, ∃ z : Generic (tripleOrder stock) Z, ∃ y : Generic (tripleOrder stock₃) (projected l' Z),
    Pulse s₀ g stock N z h ∧ Pulse s₃ g₃ stock₃ N' y h' ∧
    ∃ (i : Inclusion (s₀.world g) (Later s₀ h)) (j : Inclusion (s₃.world g₃) (Later s₃ h'))
      (k : Inclusion (Later s₀ h) (Later s₃ h')), ∃ F Y,
      Wing N z i F ∧ Wing N' y j Y ∧ Function.Surjective k.j ∧
      (∀ t, k.j (i.j t) = j.j (l'.j t)) ∧ k.j F = Y ∧
      (∀ t, k.j (interpret (Later s₀ h) F (i.j t)) = interpret (Later s₃ h') Y (j.j (l'.j t))) ∧
      (∀ x, i.j ((checkInclusion s₀.site (s₀.before g)).j x) =
        (checkInclusion (Cross.graph (cut_order s₀.it.orderOn s₀.right))
          (segment_generic s₀.it s₀.next s₀.right h)).j x) ∧
      (∀ x, j.j ((checkInclusion s₃.site (s₃.before g₃)).j x) =
        (checkInclusion (Cross.graph (cut_order s₃.it.orderOn s₃.right))
          (segment_generic s₃.it s₃.next s₃.right h')).j x) ∧
      ∀ t, t ∈ Z ↔ l'.j t ∈ projected l' Z

include ont in
theorem couple
    {h : Generic (internalOrder s₀.it.orderOn) G₁}
    {h' : Generic (internalOrder s₃.it.orderOn) G'}
    (y : Generic (tripleOrder stock₃) (projected l' Z'))
    (w : Pulse s₀ g stock N z' h)
    (w' : Pulse s₃ g₃ stock₃ N' y h') :
    Coupled s₀ g stock s₃ g₃ stock₃ l' N N' h h' := by
  obtain ⟨i,mi,_,b,t,eq,r⟩ := w.2.2
  obtain ⟨j,mj,_,c,u,eq',r'⟩ := w'.2.2
  have v : Wing N z' i _ := ⟨r,b,t,eq,rfl⟩
  have v' : Wing N' y j _ := ⟨r',c,u,eq',rfl⟩
  obtain ⟨k,sk,fk,ff,name⟩ := synchronize l' ont N z' N' y v v'
  exact ⟨Z',z',y,w,w',i,j,k,_,_,v,v',sk,fk,ff,name,mi,mj,fun _ => (projected_iff l' _).symm⟩

end IU13B1.Prior
