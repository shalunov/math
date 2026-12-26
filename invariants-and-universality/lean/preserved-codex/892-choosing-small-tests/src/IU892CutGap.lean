import IU892CutDistribution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
namespace IU892Transfer
universe u
section
open IU823FO IU821FO
variable {M : Model.{u}} {j m l : N M}

theorem double_gap (h : l < times m j) :
    S (plus l l) < times (plus m m) j := by
  rw [times_plus]
  have t := sum_mono (Sle.mpr h) (Sle.mpr h)
  rw [sp,ps] at t
  exact Sle.mp t

theorem shift_gap (i : N M) (h : S l < times m j) :
    ∃ p, (p = 0 ∨ p < times i l) ∧ times (S i) l < plus p (times m j) := by
  rw [time_succ]
  rcases casesN (times i l) with hz | ⟨p,hp⟩
  · rw [hz]
    exact ⟨0,.inl rfl,strictR 0 (trans (next _) h)⟩
  rw [hp,sp]
  exact ⟨p,.inr (next _),by rw [← ps]; exact strictR _ h⟩
end

open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
variable {X : Type u} [L.Structure X] {w mu c a b v : X}
variable (Z : ZF X) (hw : Omega w) (hm : Probability mu c w)
local notation "B" => native Z hw

theorem as_pos {n : N B} (h : Positive n.v) : 0 < n := by
  rcases IU823FO.casesN n with rfl|⟨i,rfl⟩
  · obtain ⟨x,t⟩ := h
    exact (zero_empty Z hw x t).elim
  exact IU823FO.ltS.mpr (IU823FO.zle _)

include hm in
theorem pos_gap {j : N B} (h : PositiveAt mu b (1 : N B).v j.v) :
    ∃ m l : N B, 0 < l ∧ S l < times m j ∧ PositiveAt mu b m.v l.v := by
  obtain ⟨r,g,p⟩ := h
  obtain ⟨_,_,_,H,_⟩ := id hm
  obtain ⟨u,v,t,lt⟩ := (H _ _ g).2.2 _ _ p
  obtain ⟨uw,vw,pv⟩ := ((H _ _ g).record t).1
  let m : N B := ⟨u,uw⟩
  let l : N B := ⟨v,vw⟩
  have ll := (rat_cmp Z hw 1 j m l).mp lt
  rw [times_one] at ll
  have pl := as_pos Z hw (n:=l) pv
  have e : times m (plus l l) = times (plus m m) l := by rw [times_right,times_plus]
  have p' := IU823FO.tll pl (IU823FO.leP l l)
  exact ⟨_,_,p',double_gap ll,pos_le Z hw hm p' (.inl e.symm) ⟨_,g,t⟩⟩

include hm in
theorem sum_above (ha : BorelSet a c w) (hb : BorelSet b c w)
    (dis : DisjointIn a b) (hv : JoinSet v a b) (i j m n d : N B)
    (j0 : 0 < j) (d0 : 0 < d)
    (la : m = 0 ∨ PositiveAt mu a m.v d.v) (lb : PositiveAt mu b n.v d.v)
    (cmp : times i d < times (plus m n) j) : PositiveAt mu v i.v j.v := by
  obtain ⟨s,hs,F,_,_,_,add,_⟩ := hm
  obtain ⟨A,ga⟩ := F.2.1 _ ((hs _).mpr ha)
  obtain ⟨V,gv⟩ := F.2.1 _ ((hs _).mpr (BorelSet.join hv ha hb))
  obtain ⟨T,gb,t⟩ := lb
  refine ⟨V,gv,(add _ _ _ _ _ _ ga gb dis hv gv _ _ (rat Z hw i j j0)).mpr
    ⟨_,_,_,_,rat Z hw m d d0,n.ok,(plus m n).ok,?_,.inr t,sum_write Z hw m n,
    (rat_cmp Z hw i j _ d).mpr cmp⟩⟩
  rcases la with rfl|⟨u,g,p⟩
  · exact .inl (zero_empty Z hw)
  exact .inr (F.2.2 _ _ _ g ga ▸ p)

#print axioms sum_above
#print axioms pos_gap
end IU892Transfer
