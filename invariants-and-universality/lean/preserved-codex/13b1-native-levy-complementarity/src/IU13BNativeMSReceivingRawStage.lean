import IU13BNativeMSExactSourceRawBank
import IU13BNativeMSFrozenPrefix
import IU13BNativeMSKBCheck
import IU13BNativeMSReceivingEligible

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem actual_native_weak_raw_row_is_check (e : Inclusion M E)
    {F d π i q T j a A B : M.obj}
    (word : words M F) (grid : Grid M π) (pair : Pairing M q)
    (r : NativeWeakRawRow M F d π i q T j a A B) :
    NativeWeakRawRow E (e.j F) (e.j d) (e.j π) (e.j i) (e.j q) (e.j T)
      (e.j j) (e.j a) (e.j A) (e.j B) := by
  obtain ⟨Q,R,p,rel,c,o⟩ := r
  have em : M.Map M.empty M.empty M.omega :=
    ⟨fun a h => (M.laws.empty_spec _ h).elim,fun a h => (M.laws.empty_spec _ h).elim⟩
  have pass := passingWords_check e grid pair em p
  rw [e.natural,e.zero] at pass
  exact ⟨e.j Q,e.j R,pass,kb_relation_is_check e word (fun w h => ((p _).mp h).1) rel,
    number_cut_is_check e c,order_cut_is_check e o⟩

theorem actual_receiving_original_raw_stage_reads
    (e : Inclusion M E) {κ F d π i q T H s j n z a A B rk : M.obj} {J' : E.obj}
    (base : SourceRawBank E (e.j κ) J' (e.j F) (e.j d) (e.j π) (e.j i) (e.j q) (e.j T))
    (word : words M F) (grid : Grid M π) (pair : Pairing M q)
    (eword : words E (e.j F))
    (eloc : WeakRawRosterLocality E (e.j F) (e.j d) (e.j π) (e.j i) (e.j q) (e.j T) (e.j H))
    (hm : M.Map H M.omega M.omega) (jw : M.mem j M.omega)
    (key : WeakStageKey M s j n z a)
    (slot : PreparedRawKey M H s rk)
    (r : NativeWeakRawRow M F d π i q T j a A B) :
    E.mem (e.j rk) base.keys ∧ e.j A = E.app base.raw (e.j rk) ∧ e.j B = E.app base.cmp (e.j rk) ∧
      PackStage E (e.j κ) E.omega J' (e.j A) (e.j B) (E.app base.pack (e.j rk)) := by
  obtain ⟨Q,R,p,rel,c,o⟩ := actual_native_weak_raw_row_is_check e word grid pair r
  have hm' : E.Map (e.j H) E.omega E.omega := e.natural ▸ map_image e hm
  have jw' : E.mem (e.j j) E.omega := e.natural ▸ (e.mem _ _).mpr jw
  obtain ⟨u,us,eq,oa,ob,pack⟩ := base.read_candidate_cuts eword eloc hm' jw' p rel c o
  obtain ⟨j',n',z',a',m,v,k,hr,vp,addr⟩ := actual_prepared_raw_key_image e slot
  obtain ⟨ej,en,ez,ea⟩ := weak_stage_key_unique k (weak_stage_key_image e key)
  subst j'; subst n'; subst z'; subst a'
  have v' : ExactBitPrefix E (E.app (e.j H) (e.j j)) (e.j a) v := (map_at hm' hr).symm ▸ vp
  have uv : v = u := finite_candidate_prefix_unique v' us eq
  subst v
  have ureal : real E u := (E.laws.power_spec _ _).mpr
    (fun t tu => E.omega_ord.1 _ (hm'.2 _ jw').1 _ (us _ tu))
  exact ⟨addr.symm ▸ (base.pair _).mpr ⟨_,_,jw',ureal,rfl⟩,
    addr.symm ▸ oa,addr.symm ▸ ob,addr.symm ▸ (oa.symm ▸ ob.symm ▸ pack)⟩

end IU13B1.NativeProjection
