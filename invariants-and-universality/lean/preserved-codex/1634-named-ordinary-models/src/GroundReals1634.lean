import SubsetBound1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t s K X : ZFSet.{u}}

include B
theorem Levels.steps (v : Levels M l a b c t) :
    StepBound M omega a ∧ StepBound M a b ∧ StepBound M b c := by
  have h : StepBound M omega a := ⟨B.omega_square,v.first.1,v.first.2.1,v.first.2.2⟩
  have k : StepBound M a b := ⟨h.square B,v.second.1,v.second.2.1,v.second.2.2⟩
  exact ⟨h,k,k.square B,v.third.1,v.third.2.1,v.third.2.2⟩

theorem Ground.finite_bound (hx : X ∈ M) (f : (X : Set ZFSet.{u}).Finite) :
    Below M X omega := by
  obtain ⟨n,hn,F,hF,k⟩ := B.finite_small hx f
  exact B.compose hx B.nat ⟨F,hF,k⟩ (B.below_sub (B.transitive B.nat hn) B.nat
    (fun _ e => B.natInfinite.1.1.1 _ hn _ e))

theorem StepBound.cohen_size (h : StepBound M s K) {Q : InternalForcing M}
    (w : IsCohen M (prod K omega) omega Q) : Below M Q.carrier K := by
  have v := h.square B
  have hm := B.space.prod h.mem B.nat
  have r := v.mul B h.mem B.nat (B.idBound h.mem) (v.omega_le B)
  have y := v.mul B hm B.bits r (v.digits_le B)
  apply h.subsets B (B.space.prod hm B.bits) Q.carrier_mem B.nat (h.base.omega_le B) y
  intro q hq
  refine ⟨?_,B.finite_bound (Q.down Q.carrier_mem hq) (w.finite ⟨q,hq⟩)⟩
  intro z a
  obtain ⟨_,D,_,s,_,f⟩ := (w.cond q).mp hq
  obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (f.1 a)
  exact pair_mem_prod.mpr ⟨s i,j⟩

theorem StepBound.countable (h : StepBound M s K) (hx : X ∈ M) (k : Below M X K) :
    ∃ Y ∈ M, Below M Y K ∧ ∀ S, S ∈ Y ↔ S ∈ M ∧ S ⊆ X ∧ Below M S omega := by
  obtain ⟨V,p⟩ := B.space.power hx
  let Y := ZFSet.sep (fun S => Width M S omega) V
  have hm := B.nat
  have ym : Y ∈ M := B.sep p.1 (by unfold Width Coding; internal_def)
  have z (S) : S ∈ Y ↔ S ∈ M ∧ S ⊆ X ∧ Below M S omega := by
    unfold Y
    rw [mem_sep,p.2]
    exact ⟨fun u => ⟨u.1.1,u.1.2,B.decode_width u.1.1 hm B.natInfinite.1.1 u.2⟩,
      fun ⟨m,n,F,f,o⟩ => ⟨⟨m,n⟩,F,f,B.coding hm o⟩⟩
  exact ⟨Y,ym,h.subsets B hx ym hm (h.base.omega_le B) k (fun S u => ((z S).mp u).2),z⟩

theorem real_codes (v : Levels M l a b c t) (D : FirstStages M a c t)
    {G : Set D.full.Conditions} (g : Generic D.full G) :
    ∃ Y ∈ M, Below M Y c ∧ ∀ X ∈ extension D.full G,
      ∃ S ∈ Y, Decodes D.reals (D.m3.right G) S X := by
  have h := (v.steps B).2.2
  have d := h.square B
  have w := h.cohen_size B D.add
  have a := D.reals.carrier_mem
  have b := d.omega_le B
  have k := d.rank (B.space.prod a B.nat) (d.mul B a B.nat w b)
  obtain ⟨Y,ym,yc,choice⟩ := h.countable B (B.space.prod B.nat a) (d.mul B B.nat a b w)
  refine ⟨Y,ym,yc,fun X m => ?_⟩
  obtain ⟨S,sm,i,j,r⟩ := small_reading B D.m3 v D.m2 D.add (d.rank a w) k g m
  exact ⟨S,(choice S).mpr ⟨sm,i,j⟩,r⟩

end IU1634.Internal
