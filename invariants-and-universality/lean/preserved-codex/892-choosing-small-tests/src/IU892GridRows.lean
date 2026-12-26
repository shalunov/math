import IU892MeshPartition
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

include Z hw in
theorem finite_subset (nw : n ∈ₘ w) (ha : CardAs n a) (s : Sub b a) :
    ∃ j, j ∈ₘ w ∧ CardAs j b := by
  obtain ⟨f,hf,inj,surj⟩ := ha
  obtain ⟨u,hu⟩ := Z.cut n (fun v => ∃ x, Get (v (param f)) (v arg) x ∧ x ∈ₘ v (param b))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.atom)
  change ∀ i, i ∈ₘ u ↔ i ∈ₘ n ∧ ∃ x, Get f i x ∧ x ∈ₘ b at hu
  obtain ⟨j,jw,e,h,i,t⟩ := Avoid.card_subset Z hw nw (a:=u) (fun _ g => ((hu _).mp g).1)
  obtain ⟨r,g,l⟩ := Z.makeMap j b (fun v => ∃ y, Get (v (par e)) (v fstV) y ∧ Get (v (par f)) y (v sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.Get) (by
      intro k hk
      obtain ⟨y,q⟩ := h.total hk
      obtain ⟨x,p,m⟩ := ((hu _).mp (h.range q)).2
      refine ⟨x,⟨m,y,q,p⟩,?_⟩
      rintro a ⟨_,z,v,u⟩
      obtain rfl := h.single v q
      exact hf.single u p)
  change ∀ k x, Get r k x → ∃ y, Get e k y ∧ Get f y x at l
  refine ⟨j,jw,r,g,?_,?_⟩
  · intro p q x c d
    obtain ⟨y,m,o⟩ := l _ _ c
    obtain ⟨z,t,u⟩ := l _ _ d
    obtain rfl := inj _ _ _ o u
    exact i _ _ _ m t
  intro x hx
  obtain ⟨z,c⟩ := surj x (s _ hx)
  obtain ⟨k,d⟩ := t z ((hu _).mpr ⟨hf.1.domain c,x,c,hx⟩)
  obtain ⟨y,v⟩ := g.total (h.1.domain d)
  obtain ⟨m,a,b⟩ := l _ _ v
  obtain rfl := h.single a d
  exact ⟨k,hf.single b c ▸ v⟩

include Z hw hm in
theorem grid_rows (dw : d ∈ₘ w) (hF : Graph F T) (sep : SeparatedRows F)
    (bor : ∀ i a, Get F i a → BorelSet a c w) :
    ∃ G, Grid mu F G T c d w := by
  obtain ⟨G,hG,r⟩ := Grouped.build Z T (fun e => ∃ a p s, Get (e (par F)) (e fstV) a ∧
    Ceiling (e (par mu)) a (e (par d)) p (e (par w)) ∧ Singleton s (e fstV) ∧
    ProductOf (e sndV) s p)
    (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.conj
        apply ceilingD; apply D.conj; apply D.Singleton; apply D.ProductOf) (by
      intro i t
      obtain ⟨a,l⟩ := hF.2.1 i t
      obtain ⟨p,k⟩ := ceiling_exists Z hw hm dw a
      obtain ⟨s,v⟩ := Z.sing i
      obtain ⟨b,h⟩ := Z.product s p
      refine ⟨b,⟨a,p,s,l,k,v,h⟩,?_⟩
      rintro b' ⟨a',q,s',l',k',v',h'⟩
      obtain rfl := hF.2.2 _ _ _ l' l
      have eq : q = p := by
        rcases hw.trichotomy Z k'.1 k.1 with x|x|x
        · exact (k'.2.1 (k.2.2 _ x)).elim
        · exact x
        · exact (k.2.1 (k'.2.2 _ x)).elim
      subst q
      obtain rfl := Z.ext fun y => (v' y).trans (v y).symm
      exact Z.ext fun y => (h' y).trans (h y).symm)
  change ∀ i x, Get G i x → ∃ a p s, Get F i a ∧ Ceiling mu a d p w ∧
    Singleton s i ∧ ProductOf x s p at r
  refine ⟨G,hF,hG,sep,?_,?_⟩
  · intro i j a b x y ne z za zb
    obtain ⟨_,_,_,_,_,k,q⟩ := r _ _ x
    obtain ⟨_,_,_,_,_,u,p⟩ := r _ _ y
    obtain ⟨s,_,v,_,f⟩ := (q _).mp za
    obtain ⟨t,_,l,_,g⟩ := (p _).mp zb
    exact ne (((k _).mp v).symm.trans ((f.inj g).1.trans ((u _).mp l)))
  intro i a b x y
  obtain ⟨a',p,s,t,k,v,q⟩ := r _ _ y
  obtain rfl := hF.2.2 _ _ _ t x
  exact ⟨bor _ _ x,p,k,row_card Z v (card_identity Z _) q⟩

#print axioms grid_rows
end IU892Transfer
