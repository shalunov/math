import IU892CutScale
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c a b k x y z p q i j n : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w)

include Z hw hc in
theorem Before.digit (xc : x ∈ₘ c) (yc : y ∈ₘ c) (iw : i ∈ₘ w) (h : Before w x y)
    (ag : AgreeBefore x y i) (xp : Get x i p) (yq : Get y i q) : p ∈ₘ q ∨ p = q := by
  rcases hw.trichotomy Z ((script Z hw hc xc).range xp) ((script Z hw hc yc).range yq)
    with l|l|l
  · exact .inl l
  · exact .inr l
  · have yx : Before w y x := ⟨i,q,p,iw,BM.ag_symm ag,yq,xp,l⟩
    exact (Before.irrefl Z hw hc xc (h.trans Z hw hc xc yc xc yx)).elim

include Z hw hc in
theorem first_prefix (sa : Sub a c) (ne : ∃ x, x ∈ₘ a) (nw : n ∈ₘ w) :
    ∃ x, x ∈ₘ a ∧ ∀ y, y ∈ₘ a → Before w y x → AgreeBefore y x n := by
  refine hw.induct Z (fun e => ∃ x, x ∈ₘ e (param a) ∧
    ∀ y, y ∈ₘ e (param a) → Before (e (param w)) y x → AgreeBefore y x (e arg))
    (by apply D.ex; apply D.conj; apply D.atom; apply D.all; apply D.imp; apply D.atom
        apply D.imp; apply beforeD; apply D.AgreeBefore) ?_ ?_ n nw
  · intro z hz
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun _ _ _ => BM.ag_zero hz _ _⟩
  rintro i j iw hj ⟨x,xa,h⟩
  change x ∈ₘ a at xa
  change ∀ y, y ∈ₘ a → Before w y x → AgreeBefore y x i at h
  have xc := sa _ xa
  have mx := script Z hw hc xc
  obtain ⟨p,xp⟩ := mx.total iw
  by_cases low : ∃ y q, y ∈ₘ a ∧ Before w y x ∧ Get y i q ∧ q ∈ₘ p
  · obtain ⟨y,q,ya,yx,yq,l⟩ := low
    have yc := sa _ ya
    have my := script Z hw hc yc
    refine ⟨y,ya,fun z za zy k kj => ?_⟩
    have zc := sa _ za
    have zx := Before.trans Z hw hc zc yc xc zy yx
    have ag := BM.ag_trans Z hw mx iw (h z za zx) (BM.ag_symm (h _ ya yx))
    rcases (hj k).mp kj with ki|rfl
    · exact ag k ki
    intro u v zu yv
    obtain rfl := my.single yv yq
    exact (Before.digit Z hw hc zc yc iw zy ag zu yv).resolve_left fun m =>
      no_three Z hw hc zc yc xc zu yv xp m l
  refine ⟨x,xa,fun y ya yx k kj => ?_⟩
  have ag := h y ya yx
  rcases (hj k).mp kj with ki|rfl
  · exact ag k ki
  intro u v yu xv
  obtain rfl := mx.single xv xp
  exact (Before.digit Z hw hc (sa _ ya) xc iw yx ag yu xv).resolve_left fun l =>
    low ⟨y,u,ya,yx,yu,l⟩

include Z hw hc in
theorem initial_excess (ck : Closed k c w) (ne : ∃ x, x ∈ₘ k ∧ ¬ x ∈ₘ a)
    (nw : n ∈ₘ w) :
    ∃ x s p b, x ∈ₘ k ∧ ¬ x ∈ₘ a ∧ Word s w ∧ Graph s n ∧ Cylinder p s k ∧
      Initial b k w x ∧ ∀ y, y ∈ₘ b → ¬ y ∈ₘ a → y ∈ₘ p := by
  obtain ⟨u,du⟩ := Z.diff k a
  obtain ⟨x,xu,l⟩ := first_prefix Z hw hc (a:=u) (fun z t => ck.1 _ ((du z).mp t).1)
    (by obtain ⟨y,t⟩ := ne; exact ⟨y,(du y).mpr t⟩) nw
  obtain ⟨xk,xa⟩ := (du _).mp xu
  obtain ⟨B,hB,g⟩ := id hc
  obtain ⟨s,hs,sx⟩ := BM.restrict_script Z ((g x).mp (ck.1 _ xk)) (hw.closed Z nw)
  obtain ⟨p,r⟩ := Z.cylinder k s
  obtain ⟨b,hb⟩ := initial Z k w x
  refine ⟨x,s,p,b,xk,xa,⟨_,_,hB,nw,hs⟩,hs.1,r,hb,fun y yb ya => ?_⟩
  obtain ⟨yk,yx⟩ := (hb _).mp yb
  exact (r y).mpr ⟨yk,BM.sub_of_ag Z hs.1 (script Z hw hc (ck.1 _ yk)) (hw.closed Z nw)
    sx (BM.ag_symm (l y ((du y).mpr ⟨yk,ya⟩) yx))⟩

#print axioms initial_excess
end IU892Transfer
