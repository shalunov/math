import IU13BNativeMSCompatibleCuts
import IU13BNativeMSStageOrdinalFactors
import IU13BNativeMSLabelRestrict

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def NativeWeakRestriction (M : ZFCModel.{0}) (Y' Y N' N p : M.obj) :=
  M.Map p Y' Y ∧ (∀ b a, M.atPair p b a → M.sub a b) ∧ MeasuresBy M Y' Y N' N p

def NativeWeakEdgeProjection (M : ZFCModel.{0}) (Lo Hi Y N e p : M.obj) :=
  ∃ l h A B μ ν, M.atPair Lo e l ∧ M.atPair Hi e h ∧
    M.atPair Y l A ∧ M.atPair Y h B ∧ M.atPair N l μ ∧ M.atPair N h ν ∧
    NativeWeakRestriction M B A ν μ p

/-- Actual stock of the compatible key pairs, with the two original
coordinates represented by model-coded maps. -/
theorem native_actual_weak_edge_indices (S : M.obj) :
    ∃ I Lo Hi, M.Map Lo I S ∧ M.Map Hi I S ∧
      (∀ s t, M.mem (M.ordered s t) I ↔ M.mem s S ∧ M.mem t S ∧ EarlierWeakCandidate M s t) ∧
      ∀ e, M.mem e I → e = M.ordered (M.app Lo e) (M.app Hi e) ∧
        EarlierWeakCandidate M (M.app Lo e) (M.app Hi e) := by
  obtain ⟨D,d⟩ := M.cartesian S S
  obtain ⟨I,b⟩ := M.cut D (M.env S)
    (fun w => ∃ s t, w 0 = M.ordered s t ∧ EarlierWeakCandidate M s t)
    (by unfold EarlierWeakCandidate WeakStageKey same; sets16410)
  change ∀ e, M.mem e I ↔ M.mem e D ∧ ∃ s t, e = M.ordered s t ∧ EarlierWeakCandidate M s t at b
  obtain ⟨Lo,lo⟩ := M.relate I S (M.env S)
    (fun w => ∃ t, w 0 = M.ordered (w 1) t) (by sets16410)
  change M.Rel I S Lo (fun e s => ∃ t, e = M.ordered s t) at lo
  obtain ⟨Hi,hi⟩ := M.relate I S (M.env S)
    (fun w => ∃ s, w 0 = M.ordered s (w 1)) (by sets16410)
  change M.Rel I S Hi (fun e t => ∃ s, e = M.ordered s t) at hi
  obtain ⟨lm,lr⟩ := lo.map (by
    intro e ei
    obtain ⟨u,v,us,vs,rfl⟩ := (d _).mp ((b _).mp ei).1
    exact ⟨u,us,⟨_,rfl⟩,fun x _ ⟨y,eq⟩ => (ordered_inj (M := M) eq).1.symm⟩)
  obtain ⟨hm,hr⟩ := hi.map (by
    intro e ei
    obtain ⟨u,v,us,vs,rfl⟩ := (d _).mp ((b _).mp ei).1
    exact ⟨v,vs,⟨_,rfl⟩,fun y _ ⟨x,eq⟩ => (ordered_inj (M := M) eq).2.symm⟩)
  refine ⟨I,Lo,Hi,lm,hm,fun s t => ?_,fun e ei => ?_⟩
  · constructor
    · intro e
      obtain ⟨pd,j,k,f,c⟩ := (b _).mp e
      obtain ⟨u,v,us,vs,uv⟩ := (d _).mp pd
      have eq := ordered_inj (M := M) uv
      have eq' := ordered_inj (M := M) f
      exact ⟨eq.1.symm ▸ us,eq.2.symm ▸ vs,eq'.1.symm ▸ eq'.2.symm ▸ c⟩
    · rintro ⟨ss,ts,c⟩
      exact (b _).mpr ⟨(d _).mpr ⟨_,_,ss,ts,rfl⟩,_,_,rfl,c⟩
  · obtain ⟨_,s,t,e1,j⟩ := (b _).mp ei
    obtain ⟨x,e2⟩ := lr _ ei
    obtain ⟨y,e3⟩ := hr _ ei
    obtain ⟨sl,_⟩ := ordered_inj (M := M) (e1.symm.trans e2)
    obtain ⟨_,th⟩ := ordered_inj (M := M) (e1.symm.trans e3)
    exact ⟨by rw [←sl,←th]; exact e1,by rw [←sl,←th]; exact j⟩

/-- The literal compatible-edge restriction map, internally collected
over all compatible keys. It is uniquely determined as a graph by the
actual labels, and commutes with the measures on all modeled subsets. -/
theorem native_compatible_weak_edge_projection_roster
    {κ J JStock H F d π i q T S A B Y VY N VN : M.obj}
    (jm : M.Map J M.omega JStock) (ym : M.Map Y S VY) (nm : M.Map N S VN)
    (loc : WeakRawRosterLocality M F d π i q T H)
    (keys : ∀ s, M.mem s S → ∃ j n z a, WeakStageKey M s j n z a ∧
      M.mem j M.omega ∧ M.mem n M.omega ∧ M.sub (M.app H j) n)
    (raw : ∀ s j n z a, M.mem s S → WeakStageKey M s j n z a →
      NativeWeakRawRow M F d π i q T j a (M.app A s) (M.app B s))
    (stages : ∀ s, M.mem s S → ∃ k X p, M.mem k M.omega ∧
      SortedLabelStage M κ J k (M.app A s) (M.app B s) X (M.app Y s) p (M.app N s))
    (coh : ∀ k, M.mem k M.omega → CoherentAt M M.omega κ J k) :
    ∃ I Lo Hi W P, M.Map Lo I S ∧ M.Map Hi I S ∧ M.Map P I W ∧
      (∀ s t, M.mem (M.ordered s t) I ↔ M.mem s S ∧ M.mem t S ∧ EarlierWeakCandidate M s t) ∧
      ∀ e, M.mem e I → e = M.ordered (M.app Lo e) (M.app Hi e) ∧
        NativeWeakRestriction M (M.app Y (M.app Hi e)) (M.app Y (M.app Lo e))
          (M.app N (M.app Hi e)) (M.app N (M.app Lo e)) (M.app P e) := by
  obtain ⟨I,Lo,Hi,lo,hi,exactI,readI⟩ := native_actual_weak_edge_indices S
  obtain ⟨D,dom⟩ := M.cartesian (M.sUnion VY) (M.sUnion VY)
  obtain ⟨R,r⟩ := M.relate I (M.power D) (push Lo (push Hi (push Y (M.env N))))
    (fun w => NativeWeakEdgeProjection M (w 2) (w 3) (w 4) (w 5) (w 0) (w 1))
    (by unfold NativeWeakEdgeProjection NativeWeakRestriction MeasuresBy; sets16410)
  change M.Rel I (M.power D) R (NativeWeakEdgeProjection M Lo Hi Y N) at r
  obtain ⟨P,pm,read⟩ := select r (by
    intro e ei
    let l := M.app Lo e
    let h := M.app Hi e
    have ls := (lo.2 _ ei).1
    have hs := (hi.2 _ ei).1
    obtain ⟨k,X,p,kw,st⟩ := stages _ ls
    obtain ⟨k',X',p',kw',su⟩ := stages _ hs
    obtain ⟨f,fm,finj,fon,fo,fr⟩ := st.sort
    obtain ⟨g,gm,_,_,go,gr⟩ := su.sort
    have ⟨sub,edge⟩ := native_compatible_weak_raw_cuts loc keys raw ls hs (readI _ ei).2
    obtain ⟨b,bm,br,me⟩ := finite_label_restriction kw kw' jm (coh _ kw') sub fm finj fon gm fo go
      (fun x y xa ya => (edge _ _ xa ya).mp) st.words su.words st.labels su.labels
      st.labelMap su.labelMap fr gr st.mass su.mass
    have stock : M.mem b (M.power D) := (M.laws.power_spec _ _).mpr (fun z zb => by
      obtain ⟨a,ah,rfl⟩ := bm.1 _ zb
      exact (dom _).mpr ⟨_,_,(M.laws.union_spec _ _).mpr ⟨_,(ym.2 _ hs).1,ah⟩,
        (M.laws.union_spec _ _).mpr ⟨_,(ym.2 _ ls).1,(bm.2 _ ah).1⟩,rfl⟩)
    refine ⟨b,stock,l,h,_,_,_,_,(lo.2 _ ei).2,(hi.2 _ ei).2,(ym.2 _ ls).2,
      (ym.2 _ hs).2,(nm.2 _ ls).2,(nm.2 _ hs).2,bm,?_ ,me⟩
    intro x a xa
    have e := map_at bm xa
    exact e ▸ br _ (pair_domain bm xa).1)
  refine ⟨I,Lo,Hi,M.power D,P,lo,hi,pm,exactI,fun e ei => ⟨(readI _ ei).1,?_⟩⟩
  obtain ⟨l,h,A',B',μ,ν,el,eh,al,bh,nl,nh,z⟩ := read _ ei
  rw [←map_at ym al,←map_at ym bh,←map_at nm nl,←map_at nm nh,
    ←map_at lo el,←map_at hi eh] at z
  exact z

end IU13B1.NativeProjection
