import IU892MissCounts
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

def Cheap (mu E x n c w d : X) := ∃ a, BorelSet a c w ∧ Budget mu a d ∧
  ∀ y, y ∈ₘ c → ¬ y ∈ₘ a → ∃ r, Child r x n y c ∧ r ∈ₘ E

theorem cheapD {α : Type*} (mu E x n c w d : α) :
    D fun e : α → X => Cheap (e mu) (e E) (e x) (e n) (e c) (e w) (e d) := by
  unfold Cheap
  apply D.ex; apply D.conj; apply D.BorelSet; apply D.conj; apply D.Budget
  apply D.all; apply D.imp; apply D.atom; apply D.imp; apply D.neg; apply D.atom
  apply D.ex; apply D.conj; apply D.Child; apply D.atom

include hm in
theorem cheap_of_estimate {d q : N B} (d0 : 0 < d) (q0 : 0 < q)
    (nE : NullBorel mu t c w) (bb : BorelSet b c w)
    (bd : Budget mu b (threshold q (plus d d)).v)
    (ba : BorelSet a c w) (ds : DisjointIn b a)
    (cover : ∀ y, y ∈ₘ c → ¬ y ∈ₘ b → ¬ y ∈ₘ t → ¬ y ∈ₘ a →
      ∃ r, Child r x n y c ∧ r ∈ₘ s)
    (le : ¬ PositiveAt mu a (1 : N B).v (plus d d).v) : Cheap mu s x n c w d.v := by
  obtain ⟨p,hp⟩ := Z.join b a
  have bp := BorelSet.join hp bb ba
  have d2 := IU823FO.tll d0 (IU823FO.leP d d)
  have lo : ¬ PositiveAt mu b (1 : N B).v (plus d d).v := by
    intro u
    apply bd _ (one_spec Z hw)
    refine pos_le Z hw hm (IU823FO.tll d2 (th_big q0)) ?_ u
    rw [times_one,times_one]
    exact th_big q0
  have m := sum_bound Z hw hm bb ba ds hp 1 1 (plus d d) lo le
  have l : ¬ PositiveAt mu p (1 : N B).v d.v := by
    intro g
    apply m
    apply pos_le Z hw hm d2 _ g
    rw [times_one,times_plus,times_one]
    exact IU823FO.refl _
  obtain ⟨v,hv⟩ := Z.join p t
  obtain ⟨e,he⟩ := Z.diff v p
  have bv := BorelSet.join hv bp nE.1
  have ne := null_sub Z hw hm (bv.relative_diff Z bp he) nE
    (fun _ h => ((hv _).mp ((he _).mp h).1).resolve_left ((he _).mp h).2)
  obtain ⟨r,g,f⟩ := matching_of_null_gap Z hw hm bp bv (fun _ h => (hv _).mpr (.inl h)) he ne
  refine ⟨v,bv,?_,?_⟩
  · rintro o ho ⟨u,gu,z⟩
    obtain rfl := uniq_one Z hw ho
    obtain ⟨_,_,hg,_⟩ := hm
    exact l ⟨r,g,hg.2.2 _ _ _ gu f ▸ z⟩
  intro y yc yv
  exact cover y yc (fun h => yv ((hv _).mpr (.inl ((hp _).mpr (.inl h)))))
    (fun h => yv ((hv _).mpr (.inr h))) (fun h => yv ((hv _).mpr (.inl ((hp _).mpr (.inr h)))))

#print axioms cheap_of_estimate
end IU892Transfer
