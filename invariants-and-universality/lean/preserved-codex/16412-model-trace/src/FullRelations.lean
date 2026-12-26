import NameCoding
import GroundSuccessor

/-! Representing arbitrary binary relations on the realized K. Each
pair has an index in K, using the same ground sequence calculation as
in the name count. A bijection of two realized ordinals therefore
gives an internal bijection in the extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
universe u
namespace IU16410.ModelTrace
open NameProof Cardinal
variable {E : CohenExtension.{u}}

theorem Full.relation (h : Full E E.ground.K)
    (s : Set (Members E.ground E.ground.K × Members E.ground E.ground.K)) :
    ∃ r, ∀ w, E.extension.mem w r ↔ ∃ x y : Members E.ground E.ground.K,
      (x,y) ∈ s ∧ w = E.extension.ordered (E.includeGround x.val) (E.includeGround y.val) := by
  let i := E.includeGround
  let M := E.ground
  let N := E.extension
  obtain ⟨f,hf,inj⟩ := points (M := M) (E.sequences E.gch)
  let S : Set (Members M M.K) := {k | ∃ x y : Members M M.K,
    (x,y) ∈ s ∧ Point M M.empty M.one f x.val y.val k.val}
  obtain ⟨c,hc,read⟩ := h S
  have hd : FO N (fun v => ∃ x y k, N.mem x (v 1) ∧ N.mem y (v 1) ∧
      v 0 = N.ordered x y ∧ N.mem k (v 2) ∧ Point N (v 3) (v 4) (v 5) x y k) := by
    unfold Point
    membership_formula
  obtain ⟨r,hr⟩ := separate hd (push (i M.K) (push c (push (i M.empty)
    (push (i M.one) fun _ => i f)))) (bound N (i M.K) (i M.K))
  refine ⟨r,fun w => ?_⟩
  constructor
  · intro hw
    obtain ⟨x,y,k,hx,hy,he,hk,t,ht,hx',hy'⟩ := ((hr w).mp hw).2
    obtain ⟨a,ha,rfl⟩ := (E.membership _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (E.membership _ _).mp hy
    obtain ⟨j,hj,rfl⟩ := (E.membership _ _).mp (hc _ hk)
    obtain ⟨u,v,hs,hp⟩ := (read ⟨j,hj⟩).mpr hk
    obtain ⟨t',rfl,ht'⟩ := unlift_entry E ht
    obtain ⟨ea,eb⟩ := inj _ _ _ _ _ hp
      ⟨t',ht',(lift_entry E _ _ _).mp hx',(lift_entry E _ _ _).mp hy'⟩
    refine ⟨u,v,hs,?_⟩
    rw [ea,eb]
    exact he
  · rintro ⟨x,y,hs,rfl⟩
    obtain ⟨k,hk,t,ht,hx,hy⟩ := hf _ _ x.property y.property
    have ha := (lift_mem E _ _).mpr x.property
    have hb := (lift_mem E _ _).mpr y.property
    exact (hr _).mpr ⟨ordered_bound (M := N) ha hb,_,_,_,
      ha,hb,rfl,(read ⟨k,hk⟩).mp ⟨x,y,hs,t,ht,hx,hy⟩,
      _,(lift_entry E _ _ _).mpr ht,(lift_entry E _ _ _).mpr hx,(lift_entry E _ _ _).mpr hy⟩

theorem Full.bijection (h : Full E E.ground.K) {a b}
    (ha : E.ground.sub a E.ground.K) (hb : E.ground.sub b E.ground.K)
    (F : Members E.ground a ≃ Members E.ground b) :
    E.extension.Equinum (E.includeGround a) (E.includeGround b) := by
  let i := E.includeGround
  let N := E.extension
  let s : Set (Members E.ground E.ground.K × Members E.ground E.ground.K) :=
    {p | ∃ x : Members E.ground a, p.1.val = x.val ∧ p.2.val = (F x).val}
  obtain ⟨r,hr⟩ := h.relation s
  have entry (x : Members E.ground a) : N.atPair r (i x.val) (i (F x).val) :=
    (hr _).mpr ⟨⟨_,ha _ x.property⟩,⟨_,hb _ (F x).property⟩,⟨x,rfl,rfl⟩,rfl⟩
  have app (x : Members E.ground a) : N.app r (i x.val) = i (F x).val := by
    apply N.laws.application _ _ _ (entry x)
    intro z hz
    obtain ⟨u,v,⟨y,hu,hv⟩,eq⟩ := (hr _).mp hz
    change u.val = y.val at hu
    change v.val = (F y).val at hv
    rw [hu,hv] at eq
    obtain ⟨he,he'⟩ := ordered_inj (M := N) eq
    have hy : x = y := Subtype.ext (E.injective _ _ he)
    subst y
    exact he'
  refine ⟨r,⟨?_,?_⟩,?_,?_⟩
  · intro w hw
    obtain ⟨u,v,⟨x,hu,hv⟩,eq⟩ := (hr _).mp hw
    change u.val = x.val at hu
    change v.val = (F x).val at hv
    rw [hu,hv] at eq
    refine ⟨_,(lift_mem E _ _).mpr x.property,?_⟩
    rw [app]
    exact eq
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := (E.membership _ _).mp hx
    have hh := app ⟨z,hz⟩
    change E.extension.app r (E.includeGround z) = _ at hh
    rw [hh]
    exact ⟨(lift_mem E _ _).mpr (F ⟨z,hz⟩).property,entry ⟨z,hz⟩⟩
  · intro x y hx hy he
    obtain ⟨z,hz,rfl⟩ := (E.membership _ _).mp hx
    obtain ⟨w,hw,rfl⟩ := (E.membership _ _).mp hy
    have he' := (app ⟨z,hz⟩).symm.trans (he.trans (app ⟨w,hw⟩))
    have eq : (⟨z,hz⟩ : Members E.ground a) = ⟨w,hw⟩ :=
      F.injective (Subtype.ext (E.injective _ _ he'))
    exact congrArg E.includeGround (congrArg Subtype.val eq)
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := (E.membership _ _).mp hy
    obtain ⟨x,hx⟩ := F.surjective ⟨w,hw⟩
    exact ⟨_,(lift_mem E _ _).mpr x.property,(app x).trans
      (congrArg E.includeGround (congrArg Subtype.val hx))⟩

theorem Full.strict (h : Full E E.ground.K) {a b}
    (hb : E.ground.sub b E.ground.K) (hc : E.ground.Card b) (ha : E.ground.mem a b) :
    #(Members E.ground a) < #(Members E.ground b) := by
  have hs := hc.1.1 _ ha
  refine lt_of_le_of_ne (sub_mk (M := E.ground) hs) ?_
  intro eq
  obtain ⟨F⟩ := Cardinal.eq.mp eq
  exact ((E.preserve E.ccc).card b).mp hc |>.2 _ ((lift_mem E _ _).mpr ha)
    (h.bijection (sub_trans (M := E.ground) hs hb) hb F)

end IU16410.ModelTrace
