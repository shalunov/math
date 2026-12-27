import RealLists1796
import PositiveGroups1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
open IU16411.Top
variable {S B : M.obj}

theorem base_count (b : Base M X S B) (le : M.AtMost S M.K) (cp : M.CountablePower M.K) :
    M.AtMost B M.K := by
  obtain ⟨D,d⟩ := M.cut (M.power S) (M.env M.omega)
    (fun s => ∃ n, M.mem n (s 1) ∧ M.Equinum (s 0) n) (by sets16410)
  have hd (F) : M.mem F D ↔ M.sub F S ∧ FiniteSet M F :=
    (d F).trans (and_congr_left' (M.laws.power_spec S F))
  have low : M.AtMost D M.K := by
    apply countable_family M.laws.K_spec.1 cp le
    intro F f
    obtain ⟨s,n,hn,e⟩ := (hd _).mp f
    exact ⟨s,ZFCModel.trans (small_of_equinum e) (sub_bound (M.omega_ord.1 _ hn))⟩
  obtain ⟨C,c⟩ := M.cut B (push D (M.env X))
    (fun s => ∃ F, M.mem F (s 1) ∧ Top.Cap M (s 2) F (s 0)) (by unfold Top.Cap; sets16410)
  have all (U) (u : M.mem U B) : ∃ F, M.mem F D ∧ Top.Cap M X F U := by
    refine b.ind (P := fun U => ∃ F, M.mem F D ∧ Top.Cap M X F U) c ?_ ?_ ?_ U u
    · have fin := finite_of_le (M.refl_bound M.empty) M.laws.infinity.1.1
      exact ⟨M.empty,(hd _).mpr ⟨empty_sub M _,fin⟩,fun _ => ⟨fun e =>
        ⟨e,fun _ h => (M.laws.empty_spec _ h).elim⟩,And.left⟩⟩
    · intro V v
      have fin := finite_of_le (M.refl_bound M.empty) M.laws.infinity.1.1
      have one (x) : M.mem x (M.adjoin M.empty V) ↔ x = V :=
        (M.adjoin_iff _ _ _).trans ⟨fun e => e.elim (fun h => (M.laws.empty_spec _ h).elim) id,.inr⟩
      exact ⟨_,(hd _).mpr ⟨fun _ h => ((one _).mp h).symm ▸ v,finite_adjoin fin (M.laws.empty_spec V)⟩,
        fun x => ⟨fun h => ⟨b.subs _ (b.basic _ v) _ h,fun _ e => ((one _).mp e).symm ▸ h⟩,
          fun h => h.2 _ ((one V).mpr rfl)⟩⟩
    · rintro A E W _ _ w ⟨F,f,a⟩ ⟨J,j,e⟩
      obtain ⟨sf,ff⟩ := (hd F).mp f
      obtain ⟨sj,fj⟩ := (hd J).mp j
      have mem (z) : M.mem z (M.sUnion (M.pair F J)) ↔ M.mem z F ∨ M.mem z J := by
        rw [M.laws.union_spec]
        constructor
        · rintro ⟨V,h,p⟩
          rcases (M.laws.pair_spec _ _ _).mp h with rfl|rfl
          · exact .inl p
          · exact .inr p
        · exact fun h => h.elim (fun p => ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),p⟩)
            (fun p => ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),p⟩)
      refine ⟨_,(hd _).mpr ⟨fun _ p => ((mem _).mp p).elim (sf _) (sj _),finite_union ff fj⟩,?_⟩
      intro x
      rw [w x,a x,e x]
      exact ⟨fun h => ⟨h.1.1,fun _ p => ((mem _).mp p).elim (h.1.2 _) (h.2.2 _)⟩,
        fun h => ⟨⟨h.1,fun _ p => h.2 _ ((mem _).mpr (.inl p))⟩,
          h.1,fun _ p => h.2 _ ((mem _).mpr (.inr p))⟩⟩
  obtain ⟨r,hr⟩ := M.relate B D (M.env X)
    (fun s => Top.Cap M (s 2) (s 1) (s 0)) (by unfold Top.Cap; sets16410)
  change M.Rel B D r (fun U F => Top.Cap M X F U) at hr
  exact ZFCModel.trans (disjoint_codes hr all (fun U V _ _ _ _ u v =>
    M.laws.ext U V fun x => (u x).trans (v x).symm)) low

variable {H P : GroupCode M} {t : M.obj}

theorem grid_count (p : Top.Pointwise H P) (ht : MetrizableSIN H t) (w : WeightLE H t M.K)
    (cp : M.CountablePower M.K) : ∃ T B S, Grid H P t T B S := by
  obtain ⟨A,a,sub,ref⟩ := basic_section ht.toGroupTopology w
  obtain ⟨S,s⟩ := M.cut (M.power P.carrier) (push M.K (push A (M.env P.carrier)))
    (fun z => ∃ i V, M.mem i (z 1) ∧ M.mem V (z 2) ∧ Cylinder M (z 3) i V (z 0))
    (by unfold Cylinder Visits; sets16410)
  have hs (U) : M.mem U S ↔ M.sub U P.carrier ∧
      ∃ i V, M.mem i M.K ∧ M.mem V A ∧ Cylinder M P.carrier i V U :=
    (s U).trans (and_congr_left' (M.laws.power_spec _ _))
  obtain ⟨B,b⟩ := generate (M := M) (S := S) (X := P.carrier) (fun _ h => ((hs _).mp h).1)
  obtain ⟨T,h⟩ := span M P.carrier B
  obtain ⟨J,j⟩ := M.cartesian M.K A
  obtain ⟨D,d⟩ := M.cartesian M.K M.K
  obtain ⟨r,hr⟩ := M.relate S J (M.env P.carrier) (fun z => ∃ i V,
    z 1 = M.ordered i V ∧ Cylinder M (z 2) i V (z 0)) (by unfold Cylinder Visits; sets16410)
  change M.Rel S J r (fun U e => ∃ i V, e = M.ordered i V ∧ Cylinder M P.carrier i V U) at hr
  have sj : M.AtMost S J := by
    apply disjoint_codes hr
    · intro U u
      obtain ⟨i,V,hi,v,c⟩ := ((hs _).mp u).2
      exact ⟨_,(j _).mpr ⟨i,V,hi,v,rfl⟩,i,V,rfl,c⟩
    · rintro U W _ _ _ _ ⟨i,V,rfl,c⟩ ⟨l,Z,e,k⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact M.laws.ext _ _ fun x => (c x).trans (k x).symm
  have low := ZFCModel.trans sj (ZFCModel.trans (product_bound j d (M.refl_bound _) a)
    (square M.laws.K_spec.1 d))
  refine ⟨T,B,S,p,ht,b,h,base_count b low cp,?_,?_⟩
  · intro U u
    obtain ⟨i,V,hi,hv,c⟩ := ((hs _).mp u).2
    exact ⟨i,V,hi,sub V hv,c⟩
  · intro i hi V v x hx hxv
    obtain ⟨W,jw,hxw,k⟩ := ref V v _ (p.ev hx hi) hxv
    obtain ⟨U,hU⟩ := M.cut P.carrier (push i (M.env W))
      (fun z => Visits M (z 0) (z 1) (z 2)) (by unfold Visits; sets16410)
    change Cylinder M P.carrier i W U at hU
    have su : M.sub U P.carrier := fun y hy => ((hU y).mp hy).1
    exact ⟨U,h.opened b _ (b.basic _ ((hs U).mpr ⟨su,i,W,hi,jw,hU⟩)),
      (cyl p hi hU hx).mpr hxw,fun y hy => k _ ((cyl p hi hU (su y hy)).mp hy)⟩

end IU1796.History
