import IU892Mesh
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

def SeparatedRows (F : X) := ∀ i j a b, Get F i a → Get F j b → i ≠ j → DisjointIn a b

theorem collect_subset (Z : ZF X) (g : Graph F T) (s : Sub U T) :
    ∃ a, SeqUnion a F U := by
  obtain ⟨r,t⟩ := Z.collect g
  obtain ⟨a,h⟩ := Z.cut r (fun v => ∃ i b, i ∈ₘ v (param U) ∧ Get (v (param F)) i b ∧ v arg ∈ₘ b)
    (by apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.Get; apply D.atom)
  refine ⟨a,fun x => (h x).trans ⟨And.right,fun e => ⟨(t x).mpr ?_,e⟩⟩⟩
  obtain ⟨i,b,p,q,hb⟩ := e
  exact ⟨i,b,s _ p,q,hb⟩

theorem collect_append (g : Graph F T) (sep : SeparatedRows F)
    (ax : ∀ y, y ∈ₘ V ↔ y ∈ₘ U ∨ y = i) (ne : ¬ i ∈ₘ U)
    (u : SeqUnion a F U) (v : SeqUnion b F V) (e : Get F i x) :
    DisjointIn a x ∧ JoinSet b a x := by
  constructor
  · intro y ya yx
    obtain ⟨j,r,ju,h,t⟩ := (u _).mp ya
    exact sep j i r x h e (fun m => ne (m ▸ ju)) y t yx
  intro y
  rw [v y,u y]
  constructor
  · rintro ⟨j,r,p,q,t⟩
    rcases (ax _).mp p with h|rfl
    · exact .inl ⟨j,r,h,q,t⟩
    exact .inr (g.2.2 _ _ _ q e ▸ t)
  rintro (⟨j,r,p,q,t⟩|y')
  · exact ⟨j,r,(ax _).mpr (.inl p),q,t⟩
  exact ⟨i,x,(ax _).mpr (.inr rfl),e,y'⟩

theorem collect_empty (u : SeqUnion a F U) (e : EmptySet U) :
    EmptySet a := fun y ya => by obtain ⟨_,_,i,_⟩ := (u _).mp ya; exact e _ i


#print axioms collect_append
end IU892Transfer
