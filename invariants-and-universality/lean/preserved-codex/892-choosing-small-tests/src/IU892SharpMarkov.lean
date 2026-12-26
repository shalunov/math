import IU892SharpEstimate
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

include hc hm in
theorem half_markov {n r j q : N B} (j0 : 0 < j) (rate : plus j j < q)
    (hF : Graph F w) (bor : ∀ i a, Get F i a → BorelSet a c w)
    (pos : Sub V n.v) (l : CardAs r.v V)
    (heavy : ∀ i a, i ∈ₘ V → Get F i a → PositiveAt mu a (1 : N B).v j.v)
    (point : ∀ y, y ∈ₘ c → ∃ K, (∀ i a, i ∈ₘ V → Get F i a → y ∈ₘ a → i ∈ₘ K) ∧
      ∃ p : N B, CardAs p.v K ∧ times p q ≤ n) :
    plus r r ≤ n := by
  obtain ⟨b,hb,_⟩ := id hc
  obtain ⟨T,hT⟩ := Z.maps n.v b
  obtain ⟨m,mw,ln⟩ := word_card Z hw hb n.ok hT
  let t : N B := ⟨m,mw⟩
  have t0 : (0 : N B) < t := by
    rcases IU823FO.casesN t with e|⟨i,h⟩
    · obtain ⟨f,g,_⟩ := pattern_word Z hw hb n.ok hF c
      have o : EmptySet t.v := e.symm ▸ zero_empty Z hw
      exact (card_empty o ln _ ((hT _).mpr g)).elim
    rw [h]
    exact IU823FO.ltS.mpr (IU823FO.zle _)
  let d := times (plus t t) (plus j j)
  have d0 : 0 < d := time_pos (IU823FO.tll t0 (IU823FO.leP _ _))
    (IU823FO.tll j0 (IU823FO.leP _ _))
  obtain ⟨G,hG,sg,g⟩ := pattern_partition Z hw hb n.ok hF hT bor
  obtain ⟨L,grid⟩ := grid_rows Z hw hm d.ok hG sg (fun _ _ t => (g _ _ t).1)
  obtain ⟨H,hH,h⟩ := ticket_rows Z n.v (1 : N B).v grid.right
  obtain ⟨U,u⟩ := Z.collect grid.right
  obtain ⟨C,v⟩ := Z.collect hG
  obtain ⟨p,s,kp,ct,_,size⟩ := estimate_read Z hw (n:=t) (grid_estimate Z hw hc hm
    d0 grid t.ok ln (BM.sub_refl _) v u)
  have sub (i a : X) (e : Get H i a) : Sub a U := by
    intro x xa
    obtain ⟨r,v,q,_,l,m⟩ := (h _ _ e _).mp xa
    exact (u _).mpr ⟨r,v,q,l,m⟩
  obtain ⟨p',row,col⟩ := double_count Z hw hH ct sub pos l d j q (by
    intro i a iv e
    obtain ⟨Y,r⟩ := hF.2.1 _ (hw.closed Z n.ok _ (hH.domain e))
    exact ticket_lower Z hw hc hm d0 hb hT (l:=t) ln grid n.ok hF (bor _ _ r)
      (fun _ _ t => (g _ _ t).2) (hH.domain e) r (h _ _ e) (heavy _ _ iv r)) (by
    intro x xu
    obtain ⟨r,y,rt,k,xy⟩ := (u _).mp xu
    obtain ⟨a,wa⟩ := hG.2.1 r rt
    obtain ⟨_,p,q,qa⟩ := grid.read _ _ _ wa k
    have ne : ∃ z, z ∈ₘ a := by
      by_contra no
      have ea : EmptySet a := fun z t => no ⟨z,t⟩
      have eq : EmptySet p := fun i t => null_avoid hm (empty_closed_null Z hw hc hm ea).2 (q.2.2 _ t)
      exact card_empty eq qa x xy
    obtain ⟨z,za⟩ := ne
    obtain ⟨zc,zp⟩ := ((g _ _ wa).2 _).mp za
    obtain ⟨K,s,t⟩ := point z zc
    refine ⟨K,?_,t⟩
    intro i a iv e xa
    obtain ⟨Y,r'⟩ := hF.2.1 _ (hw.closed Z n.ok _ (hH.domain e))
    exact s i Y iv r' ((zp _ _ (hH.domain e) r').mpr (ticket_support grid.sep' k xy (h _ _ e) xa)))
  exact sharp_count t0 j0 rate (IU823FO.ll size (IU823FO.monoL _ (Ceiling.le Z hw hm kp))) row col

#print axioms half_markov
end IU892Transfer
