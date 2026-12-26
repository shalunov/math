import IU892GDExhaustion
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

/-- Both maps are model elements. Their domains are conull F-sigma
sets with actual internal closed sequences, and the graphs are inverse
there. Equality of every Borel probability cut holds in both directions. -/
structure ModNull (mu ν a b h g c w : X) : Prop where
  leftRows : ClosedRows a c w
  rightRows : ClosedRows b c w
  left : FullOn mu a c w
  right : FullOn ν b c w
  inv : InversePair h g a b c w
  toRight : Push mu ν h c w
  toLeft : Push ν mu g c w

include Z in
theorem ModNull.transport (l : ModNull mu ν a b h g c w) (bt : BorelSet t c w) :
    (∃ p, Pre h t p ∧ BorelSet p c w ∧ (NullBorel ν t c w ↔ NullBorel mu p c w)) ∧
    (∃ q, Pre g t q ∧ BorelSet q c w ∧ (NullBorel mu t c w ↔ NullBorel ν q c w)) := by
  obtain ⟨p,u⟩ := pre_exists Z l.inv.forward.1 t
  obtain ⟨q,v⟩ := pre_exists Z l.inv.backward.1 t
  exact ⟨⟨p,u,push_null Z l.inv.forward l.left.1 l.inv.forwardWords l.toRight bt u⟩,
    ⟨q,v,push_null Z l.inv.backward l.right.1 l.inv.backwardWords l.toLeft bt v⟩⟩

include Z hw hc hm ad in
theorem restrict_isomorphism (hd : GD d c w) (full : FullOn mu d c w)
    (hf : MapTo f d c) (inj : InjectiveOn f) (ct : ContinuousOn f d c w)
    (p : Push mu ν f c w) : ∃ a b h g, Sub a d ∧ ModNull mu ν a b h g c w ∧
      ∀ x y, Get h x y ↔ x ∈ₘ a ∧ Get f x y := by
  obtain ⟨a,r,s,fa⟩ := trim_domain Z hw hc hm ad hd full
  obtain ⟨b,im⟩ := image_exists Z hf a
  have rb := rows_image Z hw hc hf ct s r im
  have rd := reads_of_continuous Z hw hc hd ct
  obtain ⟨h,g,j,t⟩ := inverse_pair Z hw hc full.1.1 hf inj ct rd s r im
  have ph := push_restrict Z hw hm full.1 hf rd p fa t
  obtain ⟨fb,pg⟩ := push_back Z hw hm fa (rows_borel Z hw hc rb) j ph
  exact ⟨a,b,h,g,s,⟨r,rb,fa,fb,j,ph,pg⟩,t⟩

include Z hw hm in
theorem ratio_full_domain (norm : Normalized ν mu k c w) (bk : BorelSet k c w)
    (nk : ¬ NullBorel mu k c w) : ¬ NullBorel ν k c w :=
  fun n => nk ((normalized_null Z hw hm norm bk bk
    (b:=k) (fun _ => ⟨fun l => ⟨l,l⟩,And.left⟩)).mp n)

include Z hw hm in
theorem full_on_restriction (norm : Normalized ν mu k c w) (bk : BorelSet k c w)
    (fa : FullOn ν a c w) (e : DiffSet v k a) : NullBorel mu v c w := by
  obtain ⟨z,hz⟩ := Z.diff c a
  exact (normalized_null Z hw hm norm bk (fa.1.diff hz) (b:=v) (by
    intro x; rw [e x,hz x]
    exact ⟨fun l => ⟨⟨bk.1 _ l.1,l.2⟩,l.1⟩,fun l => ⟨l.2,l.1.2⟩⟩)).mp (fa.2 _ hz)

#print axioms ModNull.transport
#print axioms restrict_isomorphism
end IU892Transfer
