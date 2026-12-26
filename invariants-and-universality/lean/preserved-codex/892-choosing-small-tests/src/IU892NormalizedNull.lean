import IU892Normalize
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

include Z hw hm in
theorem normalized_null (norm : Normalized ν mu k c w)
    (bk : BorelSet k c w) (ba : BorelSet a c w) (h : Cap b a k) :
    NullBorel ν a c w ↔ NullBorel mu b c w := by
  constructor
  · intro u
    refine dyadic_null Z hw hm (h.borel Z ba bk) fun j p => null_avoid norm.1 u
      ((norm.2 _ _ ba h _ _).mpr
      ((ratio_read Z hw hm 1 (pow j)).mpr ⟨pow_pos j,1,1,above_one Z hw hm k,?_⟩))
    rw [times_one,times_comm,times_one]
    exact p
  intro t
  apply null_of_budgets Z hw norm.1 ba
  intro j _ _ o _ p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r⟩ := (norm.2 _ _ ba h o j).mp p
  exact null_avoid hm t r

def FullOn (mu d c w : X) := BorelSet d c w ∧
  ∀ e, DiffSet e c d → NullBorel mu e c w

include Z hw hm in
theorem normalized_full (norm : Normalized ν mu k c w)
    (bk : BorelSet k c w) (bd : BorelSet d c w)
    (h : ∀ t, DiffSet t k d → NullBorel mu t c w) : FullOn ν d c w := by
  refine ⟨bd,?_⟩
  intro e he
  obtain ⟨t,ht⟩ := Z.diff k d
  refine (normalized_null Z hw hm norm bk (bd.diff he) (b:=t) ?_).mpr (h _ ht)
  intro x; rw [ht x,he x]
  exact ⟨fun ⟨u,v⟩ => ⟨⟨bk.1 _ u,v⟩,u⟩,fun s => ⟨s.2,s.1.2⟩⟩

include Z hw hm in
theorem norm_atomless (norm : Normalized ν mu k c w) (bk : BorelSet k c w)
    (atom : NoPointMass mu k c w) : NoPointMass ν k c w := by
  intro x s xk e
  have v := atom _ _ xk e
  exact (normalized_null Z hw hm norm bk v.1 (b:=s) (fun y =>
    ⟨fun t => ⟨t,((e y).mp t).symm ▸ xk⟩,And.left⟩)).mpr v

include Z hw hm in
theorem full_cut (h : FullOn mu d c w) : ∃ r, Get mu d r ∧ Get mu c r := by
  obtain ⟨e,t⟩ := Z.diff c d
  exact matching_of_null_gap Z hw hm h.1 ⟨BM.sub_refl _,fun _ v => v.1.2.1⟩ h.1.1 t (h.2 _ t)

#print axioms normalized_null
#print axioms normalized_full
end IU892Transfer
