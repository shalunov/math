import IU1772ResolveSquare
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

theorem join_family (W : Space M) (H : Hyp M D L) (hi : Indexed M I)
    (hn : Indexed M n) (hu : Indexed M U) (hr : R ∈ M)
    (sm : ∀ i ∈ I, Below M (payload U R i) n) :
    Below M (collect U I R) (prod I n) := by
  obtain ⟨X,hx⟩ := W.power (W.prod hu.1 hn.1)
  have ix := Indexed.power W H (Indexed.product W H hu hn) hx
  let B := pairSep (fun i g => ∃ a ∈ M, a = payload U R i ∧ Injects a n g) I X
  have v := (two hu.1 hr).cons hn.1
  have bm : B ∈ M := relation W hi.1 hx.1 v _
    (((payloadTest W (parameter v 1).up.up.up (parameter v 2).up.up.up Slot.new.up.up Slot.new).and
      (Test.inj W Slot.new (parameter v 0).up.up.up Slot.new.up)).ex)
  obtain ⟨F,fm,one,sub,all⟩ := choose_relation W hi.1 ix bm
  let T := pairSep (fun x z => split M z fun i y => ∃ g ∈ X,
    pair i g ∈ F ∧ pair x y ∈ g) U (prod I n)
  have m := two fm hx.1
  have im := Indexed.product W H hi hn
  have tm : T ∈ M := relation W hu.1 im.1 m _
    (splitTest W Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i y => ∃ g ∈ X, pair i g ∈ F ∧ pair w.2.1 y ∈ g)
      (Test.someIn W (parameter m 1).up.up.up.up
        ((Test.edge W Slot.new.up.up Slot.new (parameter m 0).up.up.up.up.up).and
          (Test.edge W Slot.new.up.up.up.up Slot.new.up Slot.new))))
  have ok {i g} (k : pair i g ∈ F) : Injects (payload U R i) n g := by
    obtain ⟨_,_,a,_,rfl,u⟩ := rel_pair.mp (sub i g k)
    exact u
  refine thin_relation W (collect_mem W hu.1 hi.1 hr) im tm ?_ ?_
  · intro x p
    obtain ⟨xu,i,iI,e⟩ := collect_iff.mp p
    obtain ⟨g,gm,G⟩ := sm i iI
    have ig := W.down hi.1 iI
    have a := payload_mem' W hu.1 hr ig
    have gx : g ∈ X := by
      refine (hx.2 _).mpr ⟨gm,?_⟩
      intro z hz
      obtain ⟨w,hw,y,hy,rfl⟩ := mem_prod.mp (G.1.1 hz)
      exact pair_mem_prod.mpr ⟨(payload_iff.mp hw).1,hy⟩
    obtain ⟨k,kx,fk⟩ := all i iI g gx (rel_pair.mpr ⟨iI,gx,_,a,rfl,G⟩)
    obtain ⟨y,ky,_⟩ := (ok fk).1.2 x (payload_iff.mpr ⟨xu,e⟩)
    have yn := (pair_mem_prod.mp ((ok fk).1.1 ky)).2
    have iy := pair_mem_prod.mpr ⟨iI,yn⟩
    exact ⟨_,iy,rel_pair.mpr ⟨xu,iy,split_iff.mpr ⟨ig,W.down hn.1 yn,k,kx,fk,ky⟩⟩⟩
  intro x y z p q
  obtain ⟨i,_,w,_,rfl⟩ := mem_prod.mp (rel_pair.mp p).2.1
  obtain ⟨g,_,fg,e⟩ := (split_iff.mp (rel_pair.mp p).2.2).2.2
  obtain ⟨k,_,fk,l⟩ := (split_iff.mp (rel_pair.mp q).2.2).2.2
  exact (ok fg).2 _ _ _ e (one i k g fk fg ▸ l)

theorem to_previous (W : Space M) (ht : t ∈ M) (nt : Next M n t) (ha : a ∈ M)
    (sm : SmallIn M t a) : Below M a n := by
  obtain ⟨b,hb,_,k⟩ := sm
  exact compose_injections W ha (W.down ht hb) (W.down ht nt.1) k (previous W ht nt hb)

theorem successor_sum (W : Space M) (H : Hyp M D L)
    (hn : Indexed M n) (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D)
    (ht : Indexed M t) (nt : Next M n t) (hu : Indexed M U)
    (hr : R ∈ M) (hk : I ∈ t) (sm : ∀ i ∈ I, SmallIn M t (payload U R i)) :
    SmallIn M t (collect U I R) := by
  have m := indexed_part W ht nt.2.1.1 hk
  have l := join_family W H m hn hu hr (fun j hj => to_previous W ht.1 nt
    (payload_mem' W hu.1 hr (W.down m.1 hj)) (sm j hj))
  have r := times W m.1 hn.1 hn.1 hn.1 (previous W ht.1 nt hk) (identity_below W hn.1 (fun _ k => k))
  have mm := collect_mem W hu.1 m.1 hr
  exact ⟨n,nt.1,reg.1.1,compose_injections W mm (W.prod hn.1 hn.1) hn.1
    (compose_injections W mm (W.prod m.1 hn.1) (W.prod hn.1 hn.1) l r)
    (square W H hn reg dn hi)⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
