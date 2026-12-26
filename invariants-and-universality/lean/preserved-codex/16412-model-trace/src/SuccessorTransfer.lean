import RealizedCardinals

/-! Countable families of old subsets of K can be read as a single
relation on K. This rules out a descending sequence in the realized
old successor ordinal without assuming fullness at that ordinal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
universe u
namespace IU16410.ModelTrace
open NameProof Cardinal InvariantsUniversality.OmittedGroup
variable {E : CohenExtension.{u}}

theorem Full.family (h : Full E E.ground.K)
    (U : Nat → Members E.ground (E.ground.power E.ground.K)) :
    ∃ r, ∀ n y,
      E.extension.atPair r (E.includeGround (numeral E.ground n)) y ↔
        E.extension.mem y (E.includeGround (U n).val) := by
  let M := E.ground
  let s : Set (Members M M.K × Members M M.K) :=
    {p | ∃ n, p.1.val = numeral M n ∧ M.mem p.2.val (U n).val}
  obtain ⟨r,hr⟩ := h.relation s
  refine ⟨r,fun n y => ?_⟩
  rw [Sets.atPair,hr,E.membership]
  constructor
  · rintro ⟨x,z,⟨m,hx,hz⟩,he⟩
    obtain ⟨ha,hb⟩ := ordered_inj (M := E.extension) he
    have en : natCode M n = natCode M m := Subtype.ext ((E.injective _ _ ha).trans hx)
    obtain rfl := natCode_injective _ en
    exact ⟨_,hz,hb.symm⟩
  · rintro ⟨z,hz,rfl⟩
    have hn := M.laws.K_spec.1.1.1.1 _ (omega_lt_K M) _ (numeral_mem M n)
    have hk := (M.laws.power_spec _ _).mp (U n).property z hz
    exact ⟨⟨_,hn⟩,⟨_,hk⟩,⟨n,rfl,hz⟩,rfl⟩

theorem Full.successor_wf (h : Full E E.ground.K) {b}
    (he : E.ground.Equinum (E.ground.power E.ground.K) b) :
    WellFounded (before E.ground b) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨seq,desc⟩
  obtain ⟨f,hf,_,ho⟩ := he
  have pre (n : Nat) : ∃ a : Members E.ground (E.ground.power E.ground.K),
      E.ground.atPair f a.val (seq n).val := by
    obtain ⟨c,hc,eq⟩ := ho _ (seq n).property
    exact ⟨⟨c,hc⟩,eq ▸ (hf.2 _ hc).2⟩
  choose U hU using pre
  obtain ⟨r,hr⟩ := h.family U
  let N := E.extension
  let i := E.includeGround
  have hd : FO N (fun s => ∃ x c, N.mem x (s 1) ∧ N.atPair (s 2) c (s 0) ∧
      ∀ y, N.mem y c ↔ N.atPair (s 3) x y) := by membership_formula
  obtain ⟨a,ha⟩ := separate hd (push (i E.ground.omega) (push (i f) fun _ => r)) (i b)
  have hit (n : Nat) : N.mem (i (seq n).val) a :=
    (ha _).mpr ⟨(lift_mem E _ _).mpr (seq n).property,_,_,
      (lift_mem E _ _).mpr (numeral_mem E.ground n),
      (lift_entry E _ _ _).mpr (hU n),fun y => (hr n y).symm⟩
  have hne : a ≠ N.empty := by
    intro e
    have hm := hit 0
    rw [e] at hm
    exact N.laws.empty_spec _ hm
  obtain ⟨w,hw,hmin⟩ := N.laws.foundation a hne
  obtain ⟨hw',x,c,hx,hc,hread⟩ := (ha w).mp hw
  obtain ⟨z,_,rfl⟩ := (E.membership _ _).mp hw'
  obtain ⟨m,hm,rfl⟩ := (E.membership _ _).mp hx
  have hω := h.restrict (E.ground.laws.K_spec.1.1.1.1 _ (omega_lt_K E.ground))
  obtain ⟨n,hn⟩ := hω.nat_surjective ⟨m,hm⟩
  have eq : numeral E.ground n = m := congrArg Subtype.val hn
  subst m
  have ec : c = i (U n).val := N.laws.ext _ _ fun y => (hread y).trans (hr n y)
  subst c
  have ez := map_unique (M := E.ground) hf ((lift_entry E _ _ _).mp hc) (hU n)
  subst z
  exact hmin _ ((lift_mem E _ _).mpr (desc n)) (hit (n+1))

theorem Full.old_power_bound (h : Full E E.ground.K) :
    #(Members E.ground (E.ground.power E.ground.K)) ≤ Order.succ #(Members E.ground E.ground.K) := by
  obtain ⟨b,hn,he⟩ := E.gch _ E.ground.laws.K_spec.1
  exact (internal_mk (M := E.ground) he).trans_le
    (next_bound (M := E.ground) hn (h.successor_wf he))

theorem Full.upper (h : Full E E.ground.K) :
    2 ^ fixedK.{u} ≤ Order.succ fixedK.{u} := by
  have hp := h.power
  rw [(E.preserve E.ccc).K,mk_set,h.K] at hp
  have bound := (internal_count E).trans h.old_power_bound
  rw [h.K] at bound
  exact hp.trans_le bound

/-- The older full trace entails the one representability condition.
No old type codes are needed in the other direction in this development. -/
theorem of_trace (R : TraceRealization E) : Full E E.ground.K := by
  rw [← R.K_code]
  intro s
  obtain ⟨y,hy,read⟩ := R.full R.oldK (R.elem R.oldK ⁻¹' s)
  refine ⟨y,hy,?_⟩
  intro x
  obtain ⟨j,rfl⟩ := (R.elem R.oldK).surjective x
  exact read j

end IU16410.ModelTrace
