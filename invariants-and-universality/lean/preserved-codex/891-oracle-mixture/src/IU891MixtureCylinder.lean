import IU891RandomHull
import IU892InnerRegular
import IU892PushMeasure

/-! For a single output cylinder, retain two real names. The first
reads the complement of its closed-union lower bound. The second
reads a Borel null hull of the remaining error. -/
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.Paste
open IU892Transfer
open IU891.Timed.RandomBank (Reads readsD name_exhaustion)
noncomputable section
namespace IU891.Timed.Mixture
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
variable {X : Type u} [L.Structure X] {α : Type v}
variable {w c μ ν J W f g a b h k s r y z A B F G x i d E U V t : X}

def WordCover (J W μ c w f s y z h : X) : Prop :=
  Reads J W c w z h ∧ NullBorel μ h c w ∧
    ∃ a, Reads J W c w y a ∧ BorelSet a c w ∧
      ∀ x v, Get f x v → (¬ x ∈ₘ h) → (Sub s v ↔ ¬ x ∈ₘ a)

theorem wordCoverD (J W μ c w f s y z h : α) :
    D (fun v : α → X => WordCover (v J) (v W) (v μ) (v c) (v w)
      (v f) (v s) (v y) (v z) (v h)) := by
  unfold WordCover
  apply D.conj; apply readsD; apply D.conj; apply D.NullBorel
  apply D.ex; apply D.conj; apply readsD; apply D.conj; apply D.BorelSet
  apply D.all; apply D.all; apply D.imp; apply D.Get
  apply D.imp; apply D.neg; apply D.atom
  apply D.iff; apply D.sub; apply D.neg; apply D.atom

theorem word_cover (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability μ c w) (hJ : ListsPairs J w) (hW : ListsWords W w)
    (hf : MapTo f c c) (s : X) :
    ∃ y z h, y ∈ₘ c ∧ z ∈ₘ c ∧ WordCover J W μ c w f s y z h := by
  obtain ⟨E,he⟩ := Z.cut c (fun v => ∃ b, Get (v (param f)) (v arg) b ∧
    Sub (v (param s)) b) (by apply D.ex; apply D.conj; apply D.Get; apply D.sub)
  change ∀ x, x ∈ₘ E ↔ x ∈ₘ c ∧ ∃ b, Get f x b ∧ Sub s b at he
  have sub : Sub E c := fun x m => ((he x).mp m).1
  obtain ⟨l,_,F,_,hF,_,cl,_,un,_,bl,_,le,_,max,_⟩ := coded_envelopes Z hw ad hc sub hm
  obtain ⟨a,ca⟩ := Z.diff c l
  obtain ⟨y,yc,ya⟩ := name_exhaustion Z hc hJ hW hF un ca (fun i b g => (cl i b g).1)
  obtain ⟨d,ed⟩ := Z.diff E l
  have small : OuterNull μ d c w := by
    apply inner_null_test Z hw ad hc hm (fun x m => sub x ((ed x).mp m).1)
    intro p cp pd
    exact increment_null Z hw hc hm hF un cl max cp
      (fun x xp => ((ed x).mp (pd x xp)).1)
      (fun x xl xp => ((ed x).mp (pd x xp)).2 xl)
  obtain ⟨G,B,h,hG,_,ug,dh,nh,inc,closed⟩ :=
    null_complement_exhaustion Z hw ad hc hm small
  obtain ⟨z,zc,zh⟩ := name_exhaustion Z hc hJ hW hG ug dh closed
  refine ⟨y,z,h,yc,zc,zh,nh,a,ya,bl.diff ca,fun x v g out => ?_⟩
  have xc := hf.1.domain g
  constructor
  · intro sv xa
    exact out (inc x ((ed x).mpr ⟨(he x).mpr ⟨xc,v,g,sv⟩,((ca x).mp xa).2⟩))
  · intro na
    have xl : x ∈ₘ l := Classical.byContradiction fun nl => na ((ca x).mpr ⟨xc,nl⟩)
    obtain ⟨_,u,r,su⟩ := (he x).mp (le x xl)
    exact hf.single r g ▸ su

end IU891.Timed.Mixture
