import IU892TicketRows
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

/-- A common finite incidence matrix for all the given Borel rows.
Every column has an actual witness to its positive entries. -/
structure Samples (mu F H U c n : X) (d t : N B) : Prop where
  positive : 0 < d
  finite : CardAs t.v U
  size : t ≤ plus d (plus d d)
  rows : Graph H n
  inside : ∀ i a, Get H i a → Sub a U
  mass : ∀ i a s, Get F i a → Get H i s →
    ∃ p : N B, CardAs p.v s ∧ ¬ PositiveAt mu a p.v d.v
  support : ∀ x, x ∈ₘ U → ∃ y, y ∈ₘ c ∧ ∀ i a s, Get F i a → Get H i s → x ∈ₘ s → y ∈ₘ a

include hc hm in
theorem finite_samples (nw : n ∈ₘ w) (hF : Graph F w) (bor : ∀ i a, Get F i a → BorelSet a c w) :
    ∃ H U, ∃ d t : N B, Samples Z hw mu F H U c n d t := by
  obtain ⟨b,hb,_⟩ := id hc
  obtain ⟨T,hT⟩ := Z.maps n b
  obtain ⟨l,lw,ln⟩ := word_card Z hw hb nw hT
  let d : N B := ⟨l,lw⟩
  have d0 : (0 : N B) < d := by
    rcases IU823FO.casesN d with e|⟨i,h⟩
    · obtain ⟨r,m,_⟩ := pattern_word Z hw hb nw hF c
      have q : EmptySet d.v := e.symm ▸ zero_empty Z hw
      exact (card_empty q ln _ ((hT _).mpr m)).elim
    rw [h]
    exact IU823FO.ltS.mpr (IU823FO.zle _)
  obtain ⟨G,hG,sg,g⟩ := pattern_partition Z hw hb nw hF hT bor
  obtain ⟨L,grid⟩ := grid_rows Z hw hm d.ok hG sg (fun _ _ t => (g _ _ t).1)
  obtain ⟨H,hH,h⟩ := ticket_rows Z n (1 : N B).v grid.right
  obtain ⟨U,u⟩ := Z.collect grid.right
  obtain ⟨V,v⟩ := Z.collect hG
  obtain ⟨p,t,kp,ct,_,size⟩ := estimate_read Z hw (n:=d) (grid_estimate Z hw hc hm
    d0 grid d.ok ln (BM.sub_refl _) v u)
  refine ⟨H,U,d,t,d0,ct,IU823FO.ll size (IU823FO.monoL _ (Ceiling.le Z hw hm kp)),hH,?_,?_,?_⟩
  · intro i a e x xa
    obtain ⟨r,v,q,_,l,m⟩ := (h _ _ e _).mp xa
    exact (u _).mpr ⟨r,v,q,l,m⟩
  · intro i a s f h'
    exact ticket_volume Z hw hc hm d0 hb hT ln grid nw hF bor
      (fun _ _ t => (g _ _ t).2) (hH.domain h') f (h _ _ h')
  intro x xu
  obtain ⟨r,y,rt,k,xy⟩ := (u _).mp xu
  obtain ⟨a,wa⟩ := hG.2.1 r rt
  obtain ⟨_,q,qc,qa⟩ := grid.read _ _ _ wa k
  have ne : ∃ z, z ∈ₘ a := by
    by_contra no
    have ea : EmptySet a := fun z t => no ⟨z,t⟩
    have eq : EmptySet q := fun i t => null_avoid hm (empty_closed_null Z hw hc hm ea).2 (qc.2.2 _ t)
    exact card_empty eq qa x xy
  obtain ⟨z,za⟩ := ne
  obtain ⟨zc,zp⟩ := ((g _ _ wa).2 _).mp za
  refine ⟨z,zc,fun i a s f e xs => (zp _ _ (hH.domain e) f).mpr ?_⟩
  exact ticket_support grid.sep' k xy (h _ _ e) xs

#print axioms finite_samples
end IU892Transfer
