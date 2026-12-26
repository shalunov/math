import Preservation16410
import OrdinaryFromModel

/-! §16.4.12. The name count is a map in the extension. Its domain is
the model's own power set and its target is the included ground power
set of an actual ground product. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {a b c d : M.obj}

theorem below_next (h : M.Next a b) (hn : ¬ M.AtMost b c) : M.AtMost c a := by
  obtain ⟨k,hk,hm,hle⟩ := below_cardinal (M := M) h.1 hn
  rcases ord_compare (M := M) (ord_mem (M := M) h.1.1 h.2.1) hk.1 with hsub|hlt
  · exact trans (M := M) hle (sub_bound (M := M) hsub)
  · rcases h.2.2 _ hk hlt with he|he
    · subst k
      exact (not_self M _ hm).elim
    · exact (not_self M _ (h.1.1.1 _ hm _ he)).elim

theorem prod_le (h : M.InfiniteCard c) (hd : M.Product a b d)
    (ha : M.AtMost a c) (hb : M.AtMost b c) : M.AtMost d c := by
  obtain ⟨D,hD⟩ := M.cartesian c c
  exact trans (M := M) (product_bound (M := M) hd hD ha hb) (square (M := M) h hD)

theorem next_lift (E : CohenExtension.{u}) {k : E.ground.obj}
    (hk : E.ground.Next E.ground.K k) : E.extension.Next E.extension.K (E.includeGround k) := by
  have pr := E.preserve E.ccc
  rw [← pr.K]
  refine ⟨(pr.card _).mp hk.1,(E.toGenericPair.lift_mem _ _).mpr hk.2.1,?_⟩
  intro c hc hm
  obtain ⟨d,_,rfl⟩ := pr.ordinals _ hc.1
  exact (hk.2.2 _ ((pr.card _).mpr hc) ((E.toGenericPair.lift_mem _ _).mp hm)).imp
    (congrArg E.includeGround) (E.toGenericPair.lift_mem _ _).mpr

/-- Every actual internal subset has an ordinary code in the ground
product. Separation and internal selection yield one injective graph. -/
theorem name_bound (E : CohenExtension.{u}) {P C : E.ground.obj}
    (hP : ∀ q, E.ground.mem q P ↔ E.ground.AddCondition q)
    (hC : E.ground.Product E.ground.K P C) :
    E.extension.AtMost (E.extension.power E.extension.K)
      (E.includeGround (E.ground.power C)) := by
  let N := E.extension
  let V := E.ground
  let i := E.includeGround
  let X := E.toGenericPair
  obtain ⟨r,hr⟩ := N.relate (N.power N.K) (i (V.power C)) (push N.K (N.env E.generic))
    (fun s => ∀ x, N.mem x (s 2) → (N.mem x (s 0) ↔
      ∃ p, N.mem p (s 3) ∧ N.atPair (s 1) x p)) (by sets16410)
  apply disjoint_codes hr
  · intro y hy
    have sub := (N.laws.power_spec _ _).mp hy
    have hy' : N.sub y (i V.K) := by rw [show i V.K = N.K from (E.preserve E.ccc).K]; exact sub
    obtain ⟨z,hz,hread⟩ := ordinarySubsetNames_of_model E _ _ hy'
    have hcode : V.sub z C := by
      intro t ht
      obtain ⟨x,p,hx,hp,he⟩ := hz _ ht
      exact (hC t).mpr ⟨_,_,hx,(hP p).mpr hp,he⟩
    refine ⟨_,(X.lift_mem _ _).mpr ((V.laws.power_spec _ _).mpr hcode),?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (E.memK x).mp hx
    refine (hread _ hj).trans ?_
    constructor
    · rintro ⟨q,_,hg,hq⟩
      exact ⟨_,hg,(X.lift_atPair _ _ _).mpr hq⟩
    · rintro ⟨p,hp,he⟩
      obtain ⟨q,hq,rfl⟩ := E.conditions _ hp
      exact ⟨q,hq,hp,(X.lift_atPair _ _ _).mp he⟩
  · intro y z w hy hz _ ry rz
    apply N.laws.ext
    intro x
    constructor
    · intro hx
      have h := (N.laws.power_spec _ _).mp hy x hx
      exact (rz _ h).mpr ((ry _ h).mp hx)
    · intro hx
      have h := (N.laws.power_spec _ _).mp hz x hx
      exact (ry _ h).mpr ((rz _ h).mp hx)

/-- The witness for the successor is the old GCH successor itself.
No external cardinal comparison enters the proof. -/
theorem successor_bound (E : CohenExtension.{u}) :
    ∃ b, E.extension.Next E.extension.K b ∧
      E.extension.AtMost (E.extension.power E.extension.K) b := by
  let V := E.ground
  obtain ⟨k,hk,he⟩ := E.gch _ V.laws.K_spec.1
  obtain ⟨P,hP,hs⟩ := E.size
  obtain ⟨C,hC⟩ := V.cartesian V.K P
  have hle := prod_le (M := V) V.laws.K_spec.1 hC (V.refl_bound _) (small_of_equinum (M := V) hs)
  have h := trans (M := V) (power_mono (M := V) hle) (small_of_equinum (M := V) he)
  exact ⟨_,next_lift E hk,trans (M := E.extension) (name_bound E hP hC)
    (E.toGenericPair.lift_bound h)⟩

end IU16410.Spectrum
