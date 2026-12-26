import IU892CutClosed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d f g mu r a b e v k x y z s H i j n : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w)

def Bigger (a i f : X) := ∃ y p q, y ∈ₘ a ∧ AgreeBefore f y i ∧
  Get f i p ∧ Get y i q ∧ p ∈ₘ q

def Rightmost (a i f : X) :=
  (∃ x, x ∈ₘ a ∧ AgreeBefore f x i) ∧ ∀ j, j ∈ₘ i → ¬ Bigger a j f

theorem rightmostD {α : Type*} (a i f : α) : D fun v : α → X => Rightmost (v a) (v i) (v f) := by
  unfold Rightmost Bigger
  apply D.conj; apply D.ex; apply D.conj; apply D.atom; apply D.AgreeBefore
  apply D.all; apply D.imp; apply D.atom; apply D.neg
  apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.atom
  apply D.conj; apply D.AgreeBefore; apply D.conj; apply D.Get; apply D.conj; apply D.Get; apply D.atom

include Z hw in
theorem Rightmost.agree (hf : MapTo f w w) (hg : MapTo g w w) (iw : i ∈ₘ w)
    (h : Rightmost a i f) (ag : AgreeBefore f g i) : Rightmost a i g := by
  obtain ⟨⟨x,xa,r⟩,t⟩ := h
  refine ⟨⟨x,xa,BM.ag_trans Z hw hf iw (BM.ag_symm ag) r⟩,?_⟩
  rintro j ji ⟨y,p,q,ya,d,gp,yq,l⟩
  have jw := hw.closed Z iw j ji
  obtain ⟨u,m⟩ := hf.total jw
  obtain rfl := ag j ji _ _ m gp
  exact t j ji ⟨y,_,_,ya,BM.ag_trans Z hw hg jw
    (BM.ag_le ag (hw.transitive Z iw j ji)) d,m,yq,l⟩

include Z hw hc in
theorem no_three (xc : x ∈ₘ c) (yc : y ∈ₘ c) (zc : z ∈ₘ c)
    {p q t : X} (xp : Get x i p) (yq : Get y i q) (zt : Get z i t)
    (pq : p ∈ₘ q) (qt : q ∈ₘ t) : False := by
  obtain ⟨b,hb,hc⟩ := hc
  have cp := ((hc _).mp xc).range xp
  have cq := ((hc _).mp yc).range yq
  have ct := ((hc _).mp zc).range zt
  have h := binary_cases Z hw hb
  have pt := hw.transitive Z (hb.subOmega Z hw t ct) q qt p pq
  rcases (h q).mp cq with q0|q1
  · exact zero_empty Z hw _ (q0 ▸ pq)
  rcases (h t).mp ct with t0|t1
  · exact zero_empty Z hw _ (t0 ▸ qt)
  exact Z.irrefl _ (show t ∈ₘ t from (q1.trans t1.symm) ▸ qt)

include Z hw hc in
theorem Rightmost.step (ha : Sub a c) (hf : MapTo f w w) (iw : i ∈ₘ w) (hj : Succ j i)
    (h : Rightmost a i f) :
    ∃ g, MapTo g w w ∧ Rightmost a j g ∧ AgreeBefore f g i := by
  obtain ⟨x,xa,fx⟩ := h.1
  have xc := ha _ xa
  have mx := script Z hw hc xc
  have best : ∃ y, y ∈ₘ a ∧ AgreeBefore f y i ∧ ¬ Bigger a i y := by
    by_cases big : Bigger a i x
    · obtain ⟨y,p,q,ya,ag,xp,yq,pq⟩ := big
      refine ⟨y,ya,BM.ag_trans Z hw mx iw fx ag,?_⟩
      rintro ⟨z,u,t,za,_,yu,zt,ut⟩
      have yc := ha _ ya
      obtain rfl := (script Z hw hc yc).single yu yq
      exact no_three Z hw hc xc yc (ha _ za) xp yu zt pq ut
    · exact ⟨x,xa,fx,big⟩
  obtain ⟨y,ya,fy,tope⟩ := best
  have my := script Z hw hc (ha _ ya)
  refine ⟨y,my,⟨⟨y,ya,BM.ag_self my j⟩,fun l lj => ?_⟩,fy⟩
  rcases (hj l).mp lj with l'|rfl
  · exact (h.agree Z hw hf my iw fy).2 _ l'
  · exact tope

include Z hw hc in
theorem greatest (cl : Closed a c w) (ne : ∃ x, x ∈ₘ a) :
    ∃ x, x ∈ₘ a ∧ ∀ y, y ∈ₘ a → ¬ Before w x y := by
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product w r
  obtain ⟨q,_,e⟩ := Z.relation hp (fun v => Rightmost (v (par a)) (v fstV) (v sndV))
    (by apply rightmostD)
  change ∀ i f, Get q i f ↔ i ∈ₘ w ∧ f ∈ₘ r ∧ Rightmost a i f at e
  obtain ⟨f,hf,all⟩ := BM.branch Z hw q (by
    intro i hi
    obtain ⟨z,hz,zw⟩ := hw.1.1
    obtain rfl := Z.uniqEmpty hz hi
    obtain ⟨x,xa⟩ := ne
    have mx := script Z hw hc (cl.1 _ xa)
    exact ⟨x,mx,(e _ _).mpr ⟨zw,(hr _).mpr mx,⟨x,xa,BM.ag_self mx _⟩,
      fun _ l => (hi _ l).elim⟩⟩) (by
    intro i j f iw hj mf g
    obtain ⟨y,my,b,fy⟩ := (((e i f).mp g).2.2).step Z hw hc cl.1 mf iw hj
    exact ⟨y,my,(e _ _).mpr ⟨hw.1.2 _ _ iw hj,(hr _).mpr my,b⟩,fy⟩) (by
    intro i f iw mf g j ji k hk
    obtain ⟨_,fr,⟨x,xa,ag⟩,l⟩ := (e i f).mp g
    have s : Sub k i := fun n h => ((hk n).mp h).elim (hw.transitive Z iw _ ji n)
      (fun t => t.symm ▸ ji)
    exact (e _ _).mpr ⟨hw.1.2 _ _ (hw.closed Z iw _ ji) hk,fr,⟨x,xa,BM.ag_le ag s⟩,
      fun n h => l n (s n h)⟩) (by
    intro i f g iw mf mg v t
    exact (e _ _).mpr ⟨iw,(hr _).mpr mg,(((e i f).mp v).2.2).agree Z hw mf mg iw t⟩)
  have good (i) (hi : i ∈ₘ w) : Rightmost a i f := ((e _ _).mp (all _ hi)).2.2
  obtain ⟨b,hb,g⟩ := id hc
  have fc : f ∈ₘ c := by
    refine (g _).mpr ⟨hf.1,fun i t u => ?_⟩
    obtain ⟨j,hj⟩ := Z.succ i
    have iw := hf.1.domain u
    obtain ⟨x,xa,ag⟩ := (good j (hw.1.2 _ _ iw hj)).1
    have mx := (g x).mp (cl.1 _ xa)
    obtain ⟨v,d⟩ := mx.total iw
    exact (ag _ (BM.succ_hit hj) _ _ u d).symm ▸ mx.range d
  refine ⟨f,?_,?_⟩
  · by_contra fa
    obtain ⟨m,o,h,op⟩ := cl
    obtain ⟨s,⟨_,i,_,iw,hs⟩,sf,t⟩ := op.2 _ ((h _).mpr ⟨fc,fa⟩)
    obtain ⟨x,xa,ag⟩ := (good i iw).1
    exact ((h x).mp (t x (m _ xa)
      (BM.sub_of_ag Z hs.1 (script Z hw hc (m _ xa)) (hw.closed Z iw) sf ag))).2 xa
  · rintro y ya ⟨i,p,q,iw,ag,u,v,l⟩
    obtain ⟨j,hj⟩ := Z.succ i
    exact (good _ (hw.1.2 _ _ iw hj)).2 i (BM.succ_hit hj) ⟨y,p,q,ya,ag,u,v,l⟩

#print axioms greatest
end IU892Transfer
