import SiteSpectrum

/-! Use the original internal forcing including the actual order code.
All transport below is by equality of InternalForcing structures. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem same_forcing {P Q : InternalForcing M} (h : P.carrier = Q.carrier)
    (k : P.orderCode = Q.orderCode) : P = Q := by
  cases P
  cases Q
  cases h
  cases k
  rfl

theorem as_stage (P : InternalForcing M) :
    ∃ Q : Type u, ∃ _ : Preorder Q, ∃ c : Coding Q,
      ∃ hc : c.carrier ∈ M, ∃ ho : c.orderCode ∈ M,
        (Stage.mk c M P.down hc ho).forcing = P := by
  let Q := Shrink.{u} P.Conditions
  let e : Q ≃ P.Conditions := (equivShrink.{u} P.Conditions).symm
  let pr : Preorder Q := {
    lt := fun p q => P.le (e p) (e q) ∧ ¬ P.le (e q) (e p)
    le := fun p q => P.le (e p) (e q)
    le_refl := fun p => P.refl (e p)
    le_trans := fun _ _ _ h k => P.trans h k }
  let c : Coding Q := ⟨fun p => (e p).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  have carrier : c.carrier = P.carrier := by
    ext x
    constructor
    · intro h
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp h
      exact (e p).property
    · intro hx
      obtain ⟨p,k⟩ := e.surjective ⟨x,hx⟩
      exact ZFSet.mem_range.mpr ⟨p,congrArg Subtype.val k⟩
  have order : c.orderCode = P.orderCode := by
    ext x
    constructor
    · intro h
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp h
      exact p.property
    · intro hx
      obtain ⟨x,hx',y,hy,rfl⟩ := mem_prod.mp (P.order_sub hx)
      obtain ⟨p,k⟩ := e.surjective ⟨x,hx'⟩
      obtain ⟨q,l⟩ := e.surjective ⟨y,hy⟩
      have u : c.tag p = x := congrArg Subtype.val k
      have v : c.tag q = y := congrArg Subtype.val l
      rw [← u,← v,c.pair_iff]
      change P.le (e p) (e q)
      rw [k,l]
      exact hx
  exact ⟨Q,pr,c,carrier.symm ▸ P.carrier_mem,order.symm ▸ P.order_mem,
    same_forcing carrier order⟩

theorem required_iff {Q : Type u} [Preorder Q] (Z : Stage Q)
    (B : GroundZF Z.M) {H : Set Z.forcing.Conditions} (g : Generic Z.forcing H)
    (hd : D ∈ Z.M) (hv : V ∈ Z.M) (hj : J ∈ Z.M) :
    Required Z B H hd hv hj ↔ ¬ Forbidden B Z.forcing H ∧ Display (extension Z.forcing H) D V J := by
  have e := forced_display B g (Code.old B Z.forcing hd) (Code.old B Z.forcing hv)
    (Code.old B Z.forcing hj)
  rw [Code.old_get B hd g,Code.old_get B hv g,Code.old_get B hj g] at e
  exact and_congr_right fun _ => e.symm

def Reads (P : InternalForcing M) (B : GroundZF M) (G : Set P.Conditions) : Prop :=
  ∀ k r, r ∈ extension P G → ∀ t, t ∈ extension P G →
    Minimum (extension P G) k r t →
    ∃ x y : Code P, x.get G = r ∧ y.get G = t ∧ CodedMinimum B G k x y ∧
      ∃ p ∈ G, Force P p (Code.args x y) (minCode (ground_space P B) k)

theorem consume (B : GroundZF M) (gen : Generic P G) {A : Set δ.ToType}
    (hyp : Hyp M (ord δ) L) (hv : V ∈ M) (scale : Scale M (ord δ) L V)
    (index : AlephBound M L V a) (tab : Table M (ord δ) L V (siteSet A) T E J)
    (safe : ¬ Forbidden B P G) (showing : Display (extension P G) (ord δ) V J) :
    let N := extension P G
    Preserves M N ∧ Scale N (ord δ) L V ∧ Table N (ord δ) L V (siteSet A) T E J ∧
    Reads P B G ∧ Values N L V J A ∧ spectrum N L V δ = accumulation A := by
  obtain ⟨Q,pr,c,hc,ho,e⟩ := as_stage P
  let Z := Stage.mk c M P.down hc ho
  have go (P' : InternalForcing M) (eq : Z.forcing = P') (H : Set P'.Conditions)
      (gg : Generic P' H) (s : ¬ Forbidden B P' H)
      (d : Display (extension P' H) (ord δ) V J) :
      let N := extension P' H
      Preserves M N ∧ Scale N (ord δ) L V ∧ Table N (ord δ) L V (siteSet A) T E J ∧
      Reads P' B H ∧ Values N L V J A ∧ spectrum N L V δ = accumulation A := by
    subst P'
    have req := (required_iff Z B gg hyp.index hv tab.selected.1).mpr ⟨s,d⟩
    obtain ⟨pre,row,t,_,read,v,r⟩ :=
      at_filter (actual Z B.basic gg) (semantics Z B gg) hyp hv scale index tab req
    refine ⟨pre,row,t,?_,v,r⟩
    intro k r hr t ht m
    obtain ⟨x,y,xr,yt,m',_,k⟩ := read k r hr t ht m
    exact ⟨x,y,xr,yt,m',k⟩
  exact go P e G gen safe showing

end ClosedSites.Shared
end
