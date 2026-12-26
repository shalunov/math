import IU892SigmaImage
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

structure InversePair (h g a b c w : X) : Prop where
  forward : MapTo h a c
  backward : MapTo g b c
  inverse : ∀ x y, Get h x y ↔ Get g y x
  forwardWords : ReadsWords h c w
  backwardWords : ReadsWords g c w

include Z hw hc in
theorem inverse_pair (dc : Sub d c) (hf : MapTo f d c) (inj : InjectiveOn f)
    (ct : ContinuousOn f d c w) (words : ReadsWords f c w)
    (sa : Sub a d) (r : ClosedRows a c w) (im : ImageOf b f a) :
    ∃ h g, InversePair h g a b c w ∧
      ∀ x y, Get h x y ↔ x ∈ₘ a ∧ Get f x y := by
  obtain ⟨h,hh,t⟩ := Z.makeMap a c (fun v => Get (v (par f)) (v fstV) (v sndV))
    (by apply D.Get) (by
      intro x xa
      obtain ⟨y,p⟩ := hf.total (sa _ xa)
      exact ⟨y,⟨hf.range p,p⟩,fun _ q => hf.single q.2 p⟩)
  change ∀ x y, Get h x y → Get f x y at t
  have graph (x y : X) : Get h x y ↔ x ∈ₘ a ∧ Get f x y := by
    refine ⟨fun u => ⟨hh.1.domain u,t _ _ u⟩,fun v => ?_⟩
    obtain ⟨z,e⟩ := hh.total v.1
    exact hf.single (t _ _ e) v.2 ▸ e
  obtain ⟨g,hg,u⟩ := Z.makeMap b c (fun v => Get (v (par h)) (v sndV) (v fstV))
    (by apply D.Get) (by
      intro y yb
      obtain ⟨x,xa,e⟩ := (im _).mp yb
      exact ⟨x,⟨dc _ (sa _ xa),(graph _ _).mpr ⟨xa,e⟩⟩,fun z q => inj z x y (t _ _ q.2) e⟩)
  change ∀ y x, Get g y x → Get h x y at u
  have iv (x y : X) : Get h x y ↔ Get g y x := by
    refine ⟨fun e => ?_,u _ _⟩
    obtain ⟨z,p⟩ := hg.total ((im y).mpr ⟨x,(graph _ _).mp e⟩)
    exact inj z x y (t _ _ (u _ _ p)) (t _ _ e) ▸ p
  refine ⟨h,g,⟨hh,hg,iv,?_,?_⟩,graph⟩
  · intro s v l hs y pre
    obtain ⟨p,ep⟩ := pre_exists Z hf.1 v
    refine Cap.borel Z (a:=p) (b:=a) ?_ (words s v p hs y ep) (rows_borel Z hw hc r)
    intro x
    refine (pre x).trans ⟨?_,?_⟩
    · rintro ⟨z,e,m⟩
      exact ⟨(ep x).mpr ⟨z,t _ _ e,m⟩,hh.1.domain e⟩
    rintro ⟨xp,xa⟩
    obtain ⟨z,e,m⟩ := (ep _).mp xp
    exact ⟨z,(graph _ _).mpr ⟨xa,e⟩,m⟩
  intro s v l hs y pre
  obtain ⟨p,cp⟩ := Z.cylinder a s
  refine rows_borel Z hw hc (rows_image Z hw hc hf ct (a:=p)
    (fun x xp => sa _ ((cp _).mp xp).1) (rows_word Z hw hc r hs cp) ?_)
  intro z
  refine (pre z).trans ⟨?_,?_⟩
  · rintro ⟨x,e,xv⟩
    obtain ⟨xa,fx⟩ := (graph _ _).mp ((iv _ _).mpr e)
    exact ⟨x,(cp _).mpr ⟨xa,((y _).mp xv).2⟩,fx⟩
  rintro ⟨x,xp,e⟩
  obtain ⟨xa,sx⟩ := (cp _).mp xp
  exact ⟨x,(iv _ _).mp ((graph _ _).mpr ⟨xa,e⟩),(y _).mpr ⟨dc _ (sa _ xa),sx⟩⟩

#print axioms inverse_pair
end IU892Transfer
