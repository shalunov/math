import FreeWordAction16410

/-! Associativity of the *actual* internal normalized word operation.
This uses action invariance, not an assumed quotient or free group. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7200000
set_option maxRecDepth 6800

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem last_mem (n : M.obj) : M.mem n (M.succ n) :=
  (M.mem_succ _ _).mpr (.inr rfl)

theorem normalized_assoc {A S W opp D op x y z : M.obj}
    (I : Signed M A S opp)
    (char : ∀ t, M.mem t W ↔ Code M S M.omega opp t)
    (T : ProductTable M S W opp D op) (hx : M.mem x W) (hy : M.mem y W) (hz : M.mem z W) :
    M.app op (M.ordered (M.app op (M.ordered x y)) z) =
      M.app op (M.ordered x (M.app op (M.ordered y z))) := by
  let s := M.app op (M.ordered x y)
  let t := M.app op (M.ordered y z)
  change M.app op (M.ordered s z) = M.app op (M.ordered x t)
  have hs : M.mem s W := (T.map.2 _ ((T.domain _).mpr ⟨x,y,hx,hy,rfl⟩)).1
  have ht : M.mem t W := (T.map.2 _ ((T.domain _).mpr ⟨y,z,hy,hz,rfl⟩)).1
  obtain ⟨n,l,ey,hn,L,red⟩ := (char _).mp hy
  obtain ⟨k,r,ez,hk,R,_⟩ := (char _).mp hz
  obtain ⟨p,P,_⟩ := finite_run_from_stack char ((char _).mp hx) L hn
  have s_eq : s = M.app p n := T.eval x y n l p hx hy ey hn L P
  obtain ⟨q,Q,_⟩ := finite_run_from_stack char ((char _).mp hs) R hk
  obtain ⟨f,F⟩ := nat_offset_exists hn
  obtain ⟨input,J⟩ := join_maps F hk L R
  obtain ⟨joined,Jrun,_,_,Jend⟩ := join_finite_runs hn hk F J P (s_eq ▸ Q)
  have m := (F.map.2 _ hk).1
  obtain ⟨u,U,_⟩ := normalize char J.map m
  obtain ⟨u',U',u_read⟩ := U.to_finite J.map m
  obtain ⟨q',R',r_end⟩ := suffix_run_from_reduced_prefix char hn hk F L J red U
  have t_eq : t = M.app u' (M.app f k) := by
    have eval := T.eval y z k r q' hy hz ez hk R (ey.symm ▸ R')
    exact eval.trans (r_end.trans (u_read _ (last_mem _)).symm)
  have action := normal_action I char ((char _).mp hx) m U' Jrun
  rw [← t_eq] at action
  obtain ⟨rT,kT,pT,eT,hkT,RT,raw,atEnd⟩ := action
  have PT := (raw_run_iff RT hkT).mp raw
  have right : M.app op (M.ordered x t) = M.app joined (M.app f k) :=
    (T.eval x t kT rT pT hx ht eT hkT RT PT).trans (map_at PT.map atEnd)
  exact (T.eval s z k r q hs hz ez hk R Q).trans (Jend.symm.trans right.symm)

/-- The signed reduced-word carrier and its actual internally coded
normalized product, with literal unit and associativity. No inverse
function, free universal property or metric completion is asserted. -/
theorem signed_monoid_table (A : M.obj) :
    ∃ S opp W D op, Signed M A S opp ∧
      (∀ t, M.mem t W ↔ Code M S M.omega opp t) ∧ ProductTable M S W opp D op ∧
      M.mem (M.ordered M.empty M.empty) W ∧
      (∀ x, M.mem x W →
        M.app op (M.ordered (M.ordered M.empty M.empty) x) = x ∧
        M.app op (M.ordered x (M.ordered M.empty M.empty)) = x) ∧
      (∀ x y z, M.mem x W → M.mem y W → M.mem z W →
        M.app op (M.ordered (M.app op (M.ordered x y)) z) =
          M.app op (M.ordered x (M.app op (M.ordered y z)))) := by
  obtain ⟨S,opp,I⟩ := signed_exists A
  obtain ⟨W,hW⟩ := carrier S opp
  obtain ⟨D,op,T⟩ := normalized_product_table hW
  exact ⟨S,opp,W,D,op,I,hW,T,(hW _).mpr (empty_code S opp),
    fun _ hx => normalized_unit hW T hx,
    fun _ _ _ hx hy hz => normalized_assoc I hW T hx hy hz⟩

end IU16410.FreeWord
