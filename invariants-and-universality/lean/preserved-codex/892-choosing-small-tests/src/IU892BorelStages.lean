import IU892ProbeArray
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c mu F R z b : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w)

theorem borel_stages (Z : ZF X) (hw : Omega w)
    (hR : Graph R w) (bo : ∀ i l, Get R i l → BorelSet l c w)
    (hz : EmptySet z) (bz : BorelSet z c w) :
    ∃ G, Graph G w ∧ Increasing G ∧ ∀ i l, Get G i l → Stage l z R i ∧ BorelSet l c w := by
  obtain ⟨G,hG,q⟩ := Grouped.build Z w (fun e => Stage (e sndV) (e (par z)) (e (par R)) (e fstV))
    (by apply stageD) (by
      intro i iw
      obtain ⟨l,e⟩ := Z.cut c (fun v => ∃ j b, j ∈ₘ v (param i) ∧ Get (v (param R)) j b ∧ v arg ∈ₘ b)
        (by apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.Get; apply D.atom)
      have st : Stage l z R i := by
        intro x
        refine (e x).trans ⟨fun h => .inr h.2,?_⟩
        rintro (m|⟨j,b,t,g,xb⟩)
        · exact (hz _ m).elim
        exact ⟨(bo _ _ g).1 _ xb,j,b,t,g,xb⟩
      exact ⟨l,st,fun _ h => Z.ext fun x => (h x).trans (st x).symm⟩)
  change ∀ i u, Get G i u → Stage u z R i at q
  refine ⟨G,hG,?_,fun i l t => ⟨q _ _ t,?_⟩⟩
  · intro i j a b ij r t x xa
    apply (q j b t x).mpr
    obtain h|⟨k,v,ki,g,h⟩ := (q _ _ r x).mp xa
    · exact .inl h
    exact .inr ⟨k,v,hw.transitive Z (hG.domain t) _ ij _ ki,g,h⟩
  refine hw.induct Z (fun e => ∀ a, Get (e (param G)) (e arg) a →
    BorelSet a (e (param c)) (e (param w)))
    (by apply D.all; apply D.imp; apply D.Get; apply D.BorelSet) ?_ ?_ i (hG.domain t) l t
  · intro v hv a g
    have eq : a = z := by
      refine Z.ext fun x => (q v a g x).trans ⟨?_,.inl⟩
      exact fun h => h.resolve_right fun ⟨_,_,p,_⟩ => hv _ p
    exact eq.symm ▸ bz
  intro j k jw s ih u g
  obtain ⟨a,e⟩ := hG.2.1 j jw
  obtain ⟨b,f⟩ := hR.2.1 j jw
  refine BorelSet.join (b:=b) (a:=a) ?_ (ih a e) (bo j b f)
  intro x
  rw [q k u g x,q j a e x]
  constructor
  · rintro (xz|⟨p,v,pk,m,xv⟩)
    · exact .inl (.inl xz)
    rcases (s p).mp pk with h|rfl
    · exact .inl (.inr ⟨p,v,h,m,xv⟩)
    exact .inr (hR.2.2 _ _ _ m f ▸ xv)
  rintro ((xz|⟨p,v,pj,m,xv⟩)|xb)
  · exact .inl xz
  · exact .inr ⟨p,v,(s p).mpr (.inl pj),m,xv⟩
  exact .inr ⟨j,b,BM.succ_hit s,f,xb⟩

theorem row_differences (Z : ZF X) (hF : Graph F w) (hR : Graph R w) :
    ∃ H, Graph H w ∧ ∀ i t, Get H i t → ∃ a l, Get F i a ∧ Get R i l ∧ DiffSet t a l := by
  refine Grouped.build Z w (fun v => ∃ a l, Get (v (par F)) (v fstV) a ∧
    Get (v (par R)) (v fstV) l ∧ DiffSet (v sndV) a l)
    (by apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.conj; apply D.Get; apply D.DiffSet) ?_
  intro i iw
  obtain ⟨a,g⟩ := hF.2.1 i iw
  obtain ⟨l,e⟩ := hR.2.1 i iw
  obtain ⟨t,d⟩ := Z.diff a l
  refine ⟨t,⟨a,l,g,e,d⟩,?_⟩
  rintro v ⟨a',l',g',e',d'⟩
  obtain rfl := hF.2.2 _ _ _ g' g
  obtain rfl := hR.2.2 _ _ _ e' e
  exact Z.ext fun x => (d' x).trans (d x).symm

#print axioms borel_stages
end IU892Transfer
