import GraphRestriction1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i j F : ZFSet.{u}} {P : Plain M a b c}
    (v : Levels M l a b c t) {G : Set P.locked.Conditions}

theorem move_pieces {A R D S x y q : ZFSet.{u}} (ym : y ∈ M)
    (h : Pieces M (pair x q) A R D S) : Pieces M (pair y q) A R D S := by
  obtain ⟨_,_,_,m,_,n,_,b,e,k⟩ := h
  exact ⟨_,ym,_,m,_,n,_,b,pair_inj.mpr ⟨rfl,(pair_inj.mp e).2⟩,k⟩

include B v in
theorem base_separation (g : Generic P.locked G) (p : P.add.Conditions)
    (u : i ∈ c) (w : j ∈ c) (ne : i ≠ j)
    (cov : ∃ q ∈ G, CoversTop M a (P.last.pack p q).val i) :
    ∃ x ∈ a, (∃ q ∈ G, ThinHas M (P.last.pack p q).val i x) ∧
      ¬ ∃ q ∈ G, ThinHas M (P.last.pack p q).val j x := by
  obtain ⟨q,m,k⟩ := cov
  have im := B.transitive v.third.1 u
  have jm := B.transitive v.third.1 w
  have am := v.first.1
  have pm := P.add.down P.add.carrier_mem p.property
  let L := ZFSet.sep (fun y => ∃ z ∈ M, z = pair p.val y ∧ ∃ x ∈ M, x ∈ a ∧ Activates M z i j x)
    P.locked.carrier
  have lm : L ∈ M := B.sep P.locked.carrier_mem (by unfold Activates Pieces; internal_def)
  have cons {q r : P.locked.Conditions} (l : P.locked.le q r) :
      P.full.le (P.last.pack p q) (P.last.pack p r) :=
    (P.last.order _ _ _ _).mpr ⟨P.add.refl _,l⟩
  obtain ⟨y,ym,_,h⟩ := ground_meet_below B g lm q m (by
    intro r l
    have z := covers_down B _ _ (cons l) k
    have ex : ∃ y : P.full.Conditions, P.full.le y (P.last.pack p r) ∧
        ∃ x ∈ a, Activates M y.val i j x := by
      obtain ⟨_,_,_,_,_,e,f⟩ := to_form P (P.last.pack p r).property
      have eq : P.last.pack p r = ⟨_,f.mem⟩ := Subtype.ext e
      rw [eq] at z ⊢
      exact switch_dense B v f z u w ne
    obtain ⟨s,d,x,f,A,R,T,N,A',R',T',N',e,h⟩ := ex
    obtain ⟨p',r',rfl⟩ := P.last.unpack s
    have rm := P.locked.down P.locked.carrier_mem r'.property
    exact ⟨r',((P.last.order p' p r' r).mp d).2,mem_sep.mpr
      ⟨r'.property,_,B.space.pairing pm rm,rfl,_,B.transitive am f,f,A,R,T,N,A',R',T',N',
        move_pieces pm e,h⟩⟩)
  obtain ⟨_,_,_,rfl,x,_,a',e⟩ := mem_sep.mp h
  have xb := v.second.2.1.2.1.1.1 _ v.second.2.1.1 _ a'
  have f := activates_lock (i := i) (j := j) (x := x) (P.last.pack p y)
  refine ⟨_,a',⟨y,ym,(f (P.last.pack p y) (P.full.refl _) xb e).1⟩,?_⟩
  rintro ⟨r,z,a⟩
  obtain ⟨s,_,sy,sr⟩ := g.directed ym z
  exact (activates_lock (P.last.pack p y) (P.last.pack p s) (cons sy) xb e).2 (thin_mono B (P.last.pack p r) (P.last.pack p s) (cons sr) a)

end IU1634.Internal
