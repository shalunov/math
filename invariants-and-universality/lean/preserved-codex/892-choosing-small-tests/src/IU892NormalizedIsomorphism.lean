import IU892ModNull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

open IU823FO (leP leQ ll ltS Sle nlt split_lt total refl next trans tll llt)
variable {o r p q l E D₀ ν κ : X}

/- The law of the actual coded binary sequence is fair on every
internal finite level. The inverse is defined on the image of the
conull countable union of closed sets. The two maps live in X. -/
include Z hw hc hm ad in
theorem normalized_isomorphism (ck : Closed k c w) (nk : ¬ NullBorel mu k c w)
    (atom : NoPointMass mu k c w) :
    ∃ ν ρ d f a b h g, Normalized ν mu k c w ∧ Fair Z hw ρ c ∧
      Distribution Z hw ν c k d f ∧ ContinuousOn f d c w ∧ Push ν ρ f c w ∧
      Sub a d ∧ (∀ v, DiffSet v k a → NullBorel mu v c w) ∧
      ModNull ν ρ a b h g c w ∧ (∀ x y, Get h x y ↔ x ∈ₘ a ∧ Get f x y) := by
  have bk := closed_borel Z hw hc ck
  obtain ⟨ν,norm⟩ := normalize_exists Z hw hm bk nk
  have nv := ratio_full_domain Z hw hm norm bk nk
  have atom' := norm_atomless Z hw hm norm bk atom
  have fine : Fine ν k w := fun _ l => thin_bins Z hw hc norm.1 bk atom' l
  obtain ⟨d,e,f,h,ne,H⟩ := distribution_exists Z hw hc norm.1 ad ck nv atom'
  have bd := H.gd.borel Z hw hc
  have full : FullOn ν d c w := by
    refine normalized_full Z hw hm norm bk bd ?_
    intro t et
    have bt := bk.relative_diff Z bd et
    refine (normalized_null Z hw hm norm bk bt (b:=t)
      (fun x => ⟨fun l => ⟨l,((et x).mp l).1⟩,And.left⟩)).mp ?_
    apply null_sub Z hw norm.1 bt ne
    intro x xt
    have q := (et _).mp xt
    by_contra xe
    exact q.2 ((h _).mpr ⟨q.1,xe⟩)
  have ct := distribution_continuous Z hw hc norm.1 ck H
  obtain ⟨ρ,p⟩ := push_exists Z hw norm.1 full H.graph (reads_of_continuous Z hw hc H.gd ct)
  obtain ⟨a,b,h',g,s,iv,r⟩ :=
    restrict_isomorphism Z hw hc norm.1 ad H.gd full H.graph H.inj ct p
  exact ⟨ν,ρ,d,f,a,b,h',g,norm,exact_push Z hw hc norm.1 ck atom' fine H p,H,ct,p,s,
    fun _ v => full_on_restriction Z hw hm norm bk iv.left v,iv,r⟩

theorem fair_push_bound (fair : Fair Z hw ν c) (push : Push mu ν f c w) (hc : CantorSpace c w) :
    MarginalBound Z hw mu f c := by
  intro n m P count lev a b reg pre j pos
  obtain ⟨r,g,t⟩ := pos
  exact (fair.2 _ _ P count lev a reg 1 j).mp
    ⟨r,(push.2 a b (level_borel Z hw hc reg) pre r).mpr g,t⟩

#print axioms normalized_isomorphism
#print axioms fair_push_bound
end IU892Transfer
