import NameMatrix1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
    {X Y H σ A p q i k : ZFSet.{u}}

def Poss (M O L H p q y k x : ZFSet.{u}) :=
  ∃ u ∈ M, ∃ v ∈ M, pair u p ∈ O ∧ pair v q ∈ L ∧
    (∃ r ∈ M, r = pair u v ∧ Reports M H r x y) ∧ Width M v k

def Choices (P Q : InternalForcing M) (X H p q i k : ZFSet.{u}) :=
  ZFSet.sep (Poss M P.orderCode Q.orderCode H p q i k) X

include B in
theorem choices_mem (P Q : InternalForcing M) (hx : X ∈ M) (hh : H ∈ M)
    (hp : p ∈ M) (hq : q ∈ M) (hi : i ∈ M) (hk : k ∈ M) :
    Choices P Q X H p q i k ∈ M := by
  have a := P.order_mem
  have b := Q.order_mem
  apply B.sep hx
  unfold Poss Reports Width Coding
  internal_def

theorem choices_sub (P Q : InternalForcing M) (X H p q i k : ZFSet.{u}) :
    Choices P Q X H p q i k ⊆ X := fun _ h => (mem_sep.mp h).1

theorem choices_mono (P Q : InternalForcing M) {p' : ZFSet.{u}} (l : pair p' p ∈ P.orderCode) :
    Choices P Q X H p' q i k ⊆ Choices P Q X H p q i k := by
  intro x h
  obtain ⟨a,u,hu,v,hv,t,s⟩ := mem_sep.mp h
  exact mem_sep.mpr ⟨a,u,hu,v,hv,order_mid P t l,s⟩

include B J in
theorem choices_iff (h : Reading R X Y σ H) (p : P.Conditions) (q : Q.Conditions)
    (x : ZFSet.{u}) :
    x ∈ Choices P Q X H p.val q.val i k ↔
      ∃ u : P.Conditions, ∃ v : Q.Conditions, P.le u p ∧ Q.le v q ∧
        Positive R H (J.pack u v) x i ∧ Width M v.val k := by
  constructor
  · intro e
    obtain ⟨_,u,_,v,_,a,b,⟨_,_,rfl,_,_,rfl,t⟩,z⟩ := mem_sep.mp e
    exact ⟨⟨_,(pair_mem_prod.mp (P.order_sub a)).1⟩,⟨_,(pair_mem_prod.mp (Q.order_sub b)).1⟩,
      a,b,t,z⟩
  rintro ⟨u,v,a,b,t,z⟩
  obtain ⟨l,m,_⟩ := (h.lookup _ _ _).mp t
  exact mem_sep.mpr ⟨l,_,P.down P.carrier_mem u.property,_,Q.down Q.carrier_mem v.property,a,b,
    ⟨_,R.down R.carrier_mem (J.pack u v).property,rfl,
      _,B.space.pairing (B.transitive h.left l) (B.transitive h.right m),rfl,t⟩,z⟩

include B J in
theorem fixed_left_bound (h : Reading R X Y σ H) (w : IsCohen M A omega Q)
    (p₀ : P.Conditions) (q : Q.Conditions) (z : Separates R H (J.pack p₀ q))
    (p : P.Conditions) (l : P.le p p₀) (hk : k ∈ omega)
    (S : Set ZFSet.{u}) (hs : S.Finite)
    (all : ∀ x ∈ S, ∃ v : Q.Conditions, Q.le v q ∧
      Positive R H (J.pack p v) x i ∧ Width M v.val k) :
    S.ncard ≤ clashBound (k : Set ZFSet.{u}).ncard := by
  classical
  let f := fun x => if e : x ∈ S then (all x e).choose else q
  have atx (x) (e : x ∈ S) : Q.le (f x) q ∧
      Positive R H (J.pack p (f x)) x i ∧ Width M (f x).val k := by
    unfold f
    rw [dite_eq_left e]
    exact (all x e).choose_spec
  apply cohen_width_bound B w hk S f hs (fun x e => (atx _ e).2.2)
  intro x ux y uy ne r a b
  have le := Q.trans (p := r) (q := f x) (r := q) a (atx _ ux).1
  exact ne (z (J.pack p r) ((J.order _ _ _ _).mpr ⟨l,le⟩) x y i
    (h.down B (p := J.pack p (f x)) (q := J.pack p r) ((J.order p p r (f x)).mpr ⟨P.refl p,a⟩) (atx _ ux).2.1)
    (h.down B (p := J.pack p (f y)) (q := J.pack p r) ((J.order p p r (f y)).mpr ⟨P.refl p,b⟩) (atx _ uy).2.1))

end IU1634.Internal
