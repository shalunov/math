import IU13B1RegularSmall
import IU13BWLevels
import RelayLevyExtensionNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {δ H a b : V.obj}

private theorem atmost_below_or_eq (o : V.Ordinal δ) {a b : V.obj}
    (ha : V.mem a δ) (hb : V.mem b δ) :
    ∃ m, V.mem m δ ∧ V.sub a m ∧ V.sub b m := by
  rcases o.2.2 _ _ ha hb with eq|lt|lt
  · subst b
    exact ⟨a,ha,fun _ x => x,fun _ x => x⟩
  · exact ⟨b,hb,o.2.1 _ hb _ lt,fun _ x => x⟩
  · exact ⟨a,ha,fun _ x => x,o.2.1 _ ha _ lt⟩

private theorem atmost_common_inf_card (h : Inaccessible V δ)
    (ha : V.mem a δ) (hb : V.mem b δ) :
    ∃ m, V.mem m δ ∧ V.InfiniteCard m ∧ V.AtMost a m ∧ V.AtMost b m := by
  obtain ⟨i,id,ai,bi⟩ := atmost_below_or_eq h.1.1 ha hb
  obtain ⟨j,jd,ij,ωj⟩ := atmost_below_or_eq h.1.1 id h.2.1
  obtain ⟨m,mcard,eq,u⟩ := initial (ord_mem h.1.1 jd)
  have md := u.elim (fun eq => eq.symm ▸ jd) (fun lt => h.1.1.1 _ jd _ lt)
  have am : V.AtMost a m := trans (sub_bound (fun x hx => ij _ (ai _ hx))) (small_of_equinum eq)
  have bm : V.AtMost b m := trans (sub_bound (fun x hx => ij _ (bi _ hx))) (small_of_equinum eq)
  have ωm : V.AtMost V.omega m := trans (sub_bound ωj) (small_of_equinum eq)
  have inf : V.InfiniteCard m := by
    refine ⟨mcard,?_⟩
    rcases h.1.1.2.2 _ _ h.2.1 md with eq|lt|lt
    · exact .inl eq.symm
    · exact .inr lt
    · exact (smaller V.omega_card lt ωm).elim
  exact ⟨m,md,inf,am,bm⟩

private def PowerFamily (V : ZFCModel.{0}) (H i x : V.obj) : Prop :=
  ∃ L, V.atPair H i L ∧ V.sub x L

private def PowerBound (V : ZFCModel.{0}) (H i k : V.obj) : Prop :=
  ∃ L P, V.atPair H i L ∧
    (∀ x, V.mem x P ↔ V.sub x L) ∧ V.AtMost P k

private theorem rank_cover_bound (v : levels V δ H) (o : V.Ordinal δ)
    (ad : V.mem a (V.succ δ)) {r : V.obj} (m : V.InfiniteCard r)
    (am : V.AtMost a r) (p : ∀ i, V.mem i a → V.AtMost (V.power (V.app H i)) r) :
    V.AtMost (V.app H a) r := by
  obtain ⟨_,M⟩ := v.1
  obtain ⟨R,t⟩ := V.relate a (V.app H a) (V.env H)
    (fun s => PowerFamily V (s 2) (s 0) (s 1)) (by unfold PowerFamily; sets16410)
  change V.Rel a (V.app H a) R (PowerFamily V H) at t
  refine cover_bound (r := R) m am ?_ ?_
  · intro x hx
    obtain ⟨i,hi,k⟩ := (v.2 _ ad _).mp hx
    have ii := below_top (below_le o ad hi)
    exact ⟨i,hi,(t.2 _ _ hi hx).mpr ⟨_,(M.2 _ ii).2,k⟩⟩
  · intro i hi B hB
    refine trans (sub_bound (fun x hx => ?_)) (p _ hi)
    obtain ⟨xH,j⟩ := (hB _).mp hx
    obtain ⟨L,Lh,Lx⟩ := (t.2 _ _ hi xH).mp j
    rw [←map_at M Lh] at Lx
    exact (V.laws.power_spec _ _).mpr Lx

theorem inaccessible_rank_stages_small (h : Inaccessible V δ) (v : levels V δ H)
    (ad : V.mem a δ) : IU13B1.Large.Small V δ (V.app H a) := by
  classical
  obtain ⟨_,M⟩ := v.1
  obtain ⟨Z,z⟩ := V.cut δ (push H (V.env δ))
    (fun s => ∃ L, V.atPair (s 1) (s 0) L ∧ ¬Small V (s 2) L) (by unfold IU13B1.Large.Small; sets16410)
  change ∀ i, V.mem i Z ↔ V.mem i δ ∧ ∃ L, V.atPair H i L ∧ ¬IU13B1.Large.Small V δ L at z
  apply Classical.byContradiction
  intro no
  have ne := (z _).mpr ⟨ad,_,(M.2 _ (below_top ad)).2,no⟩
  obtain ⟨k,km,first⟩ := V.laws.foundation Z (fun eq => V.laws.empty_spec _ (eq ▸ ne))
  obtain ⟨kd,kL,hk,nk⟩ := (z _).mp km
  rw [←map_at M hk] at nk
  have prev (i) (hi : V.mem i k) : IU13B1.Large.Small V δ (V.app H i) := by
    apply Classical.byContradiction
    intro n
    have id := h.1.1.1 _ kd _ hi
    exact first i hi ((z _).mpr ⟨id,_,(M.2 _ (below_top id)).2,n⟩)
  obtain ⟨R,t⟩ := V.relate k δ (V.env H)
    (fun s => PowerBound V (s 2) (s 0) (s 1)) (by unfold PowerBound; sets16410)
  change V.Rel k δ R (PowerBound V H) at t
  obtain ⟨F,f,r⟩ := select t (by
    intro i ik
    obtain ⟨b,bd,w⟩ := h.powers (prev _ ik)
    exact ⟨b,bd,_,_,(M.2 _ (below_top (h.1.1.1 _ kd _ ik))).2,V.laws.power_spec _ ,w⟩)
  obtain ⟨b,bd,bnd⟩ := small_bound h ⟨k,kd,V.refl_bound _⟩ f
  obtain ⟨c,cd,ci,kc,bc⟩ := atmost_common_inf_card h kd bd
  refine nk ⟨c,cd,rank_cover_bound v h.1.1 (below_top kd) ci kc ?_⟩
  intro i ik
  obtain ⟨L,P,e,q,inj⟩ := r _ ik
  have eq : P = V.power (V.app H i) := by
    apply V.laws.ext
    intro x
    rw [map_at M e,V.laws.power_spec]
    exact q x
  exact ZFCModel.trans (eq ▸ inj) (ZFCModel.trans (sub_bound ((ord_mem h.1.1 bd).1 _ (bnd _ ik))) bc)

theorem inaccessible_rank_enumeration (h : Inaccessible V δ) (v : levels V δ H) :
    V.Equinum δ (V.app H δ) := by
  have inf : V.InfiniteCard δ := ⟨h.1,.inr h.2.1⟩
  apply antisymm (sub_bound (v.ordinals h.1.1 (at_top _ _)))
  apply rank_cover_bound v h.1.1 (at_top _ _) inf (V.refl_bound _) 
  intro i hi
  obtain ⟨b,bd,w⟩ := h.powers (inaccessible_rank_stages_small h v hi)
  exact trans w (sub_bound (h.1.1.1 _ bd))

end IU13B2.Dyadic.InternalTree.Loom
