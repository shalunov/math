import IntegralSum1636

/-! The factorial exhaustion on the actual named group. Each stage
is handled by finite words. Exhaustion has the Boolean quantifier
order: locally choose a threshold, then work densely at each later n. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1645
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {p : A}
    {G : GroupName A lam} {h : G.abelian ⊤} {s : Permits A V} {n : ℕ}

def Stage.contains (S : Stage h) (x : Sec h) : A := (Sec.action h).seen S.basis S.dom x

def eventually (a : ℕ → A) : A := ⨆ m, ⨅ n ≥ m, a n

structure Exhaustion (h : G.abelian ⊤) where
  step : ℕ → Stage h
  total : ∀ x, eventually (fun n => (step n).contains x) = ⊤

namespace Sec
variable {t : Permits A Tag}
theorem stage_lift (hf : Free (action h) (gen h) s)
    (ht : Pure (act h n) (torsionGen h n) Prod.snd t)
    (hc : ∀ z, (act h n).seen (torsionGen h n) t z = ⊤)
    {x : Sec h} {u : Word V} (hu : active s p u)
    (he : restrict p (n • x) = restrict p (eval (gen h) u)) :
    p ≤ (stage hf ht).contains x := by
  refine local_order fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,w,hw,hw'⟩ := lift_repr hq (hu.down hqp) ((action h).eq_down hqp he)
  let y : torsion h n := ⟨restrict r (x - eval (liftGen h) w),by
    change n • restrict r (x - eval (liftGen h) w) = 0
    rw [← map_nsmul,smul_sub,map_sub,hw',sub_self]⟩
  obtain ⟨b,hb,hbr,v,hv,hv'⟩ := (act h n).read (torsionGen h n) hr (le_top.trans (hc y).ge)
  refine ⟨b,hb,hbr.trans hrq,(action h).observe (combined h n)
    (join_live.mpr ⟨hw.down hbr,hv⟩) ?_⟩
  have e : restrict b (x - eval (liftGen h) w) =
      restrict b (eval (torsionGen h n) v).val :=
    ((action h).down hbr _).symm.trans (congrArg Subtype.val hv')
  change restrict b x = restrict b _
  rw [combined_eq,map_add,← e,← map_add,add_sub_cancel]

theorem exhaust (h : G.abelian ⊤) : Nonempty (Exhaustion h) := by
  obtain ⟨s,hf,hd⟩ := denominators h
  choose t ht hc using fun m => torsion_basis h m.factorial (Nat.factorial_pos m)
  refine ⟨fun m => stage hf (ht m),fun x => top_unique (local_order fun p hp _ => ?_)⟩
  obtain ⟨q,hq,hqp,k,hk,u,hu,he⟩ := hd x p hp
  refine ⟨q,hq,hqp,le_iSup_of_le k.natAbs (le_iInf fun m => le_iInf fun hm => ?_)⟩
  have hkm : k ∣ (m.factorial : ℤ) := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr
    (Nat.dvd_factorial (Int.natAbs_pos.mpr hk) hm))
  obtain ⟨a,ha⟩ := hkm
  have he' : restrict q (k • x) = restrict q (eval (gen h) u) := he
  apply stage_lift hf (ht m) (hc m) (hu.scale a)
  rw [← natCast_zsmul,ha,mul_comm,mul_smul,map_zsmul,he',map_zsmul,map_zsmul]
end Sec
end IU.Model1636.Integral
