import IU1772ThinPowers
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem press (W : Space M) (hn : n ∈ M) (hz : Indexed M z) (oz : OrdinalSet z)
    (cf : Cof M z n) (nz : ∃ y, y ∈ z) (am : a ∈ M) (sm : SmallIn M n a)
    (fm : F ∈ M) (one : ∀ x ∈ a, ∀ y ∈ z, ∀ v ∈ z, pair x y ∈ F → pair x v ∈ F → y = v) :
    ∃ k ∈ z, ∀ x ∈ a, ∀ y ∈ z, pair x y ∈ F → y ∈ k := by
  obtain ⟨I,k,_,f,m,fn,inj⟩ := sm
  have im := W.down hn k
  let R := pairSep (fun i y => ∀ x ∈ a, pair x i ∈ f → ∀ w ∈ z, pair x w ∈ F → y = w) I z
  have v := ((two am hz.1).cons fm).cons m
  have rm : R ∈ M := relation W im hz.1 v _
    (Test.every W (parameter v 2).up.up
      ((Test.edge W Slot.new Slot.new.up.up (parameter v 0).up.up.up).imp
        (Test.every W (parameter v 3).up.up.up
          ((Test.edge W Slot.new.up Slot.new (parameter v 1).up.up.up.up).imp
            (Test.eq Slot.new.up.up Slot.new)))))
  have total (i) (hi : i ∈ I) : ∃ y ∈ z, pair i y ∈ R := by
    by_cases h : ∃ x ∈ a, pair x i ∈ f ∧ ∃ y ∈ z, pair x y ∈ F
    · obtain ⟨x,b,p,y,c,q⟩ := h
      refine ⟨_,c,rel_pair.mpr ⟨hi,c,?_⟩⟩
      intro d _ r w l s
      exact one x b y c w l q (inj _ _ _ r p ▸ s)
    obtain ⟨y,c⟩ := nz
    exact ⟨_,c,rel_pair.mpr ⟨hi,c,fun x b p w l s => (h ⟨x,b,p,w,l,s⟩).elim⟩⟩
  obtain ⟨g,gm,gn,sub⟩ := selected_fn W im hz rm total
  by_contra! bad
  apply cf.2.2 _ k
  refine ⟨g,gm,gn,?_⟩
  intro y hy
  obtain ⟨x,b,w,l,s,r⟩ := bad _ hy
  obtain ⟨i,p,_⟩ := fn.2 x b
  have hi := (pair_mem_prod.mp (fn.1 p)).2
  obtain ⟨v,t,_⟩ := gn.2 _ hi
  have eq := (rel_pair.mp (sub _ _ t)).2.2 _ b p _ l s
  exact ⟨_,hi,w,l,eq ▸ t,(oz.2.2 y hy _ l).elim Or.inr (fun e => .inl (e.resolve_right r))⟩

theorem short_count (W : Space M) (H : Hyp M D L) (hn : Indexed M n)
    (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D) (ha : a ∈ M) (b : Below M a n) :
    Below M (Short M n a) n := by
  have ca : Indexed M a := by
    obtain ⟨s,m,l,u⟩ := hn.2
    exact ⟨ha,s,m,l,compose_injections W ha hn.1 m b u⟩
  obtain ⟨X,hx⟩ := W.power ha
  have sm := short_mem W hn.1 ha
  have idx := Indexed.sub W (Indexed.power W H ca hx) sm
    (fun _ l => (hx.2 _).mpr ⟨(short_iff.mp l).2.1,(short_iff.mp l).1⟩)
  obtain ⟨F,fm,fn⟩ := b
  let R := pairSep (fun k x => ∀ v ∈ x, ∃ y ∈ k, pair v y ∈ F) n (Short M n a)
  have v := two fm ha
  have rm : R ∈ M := relation W hn.1 sm v _
    (Test.every W Slot.new (Test.someIn W Slot.new.up.up
      (Test.edge W Slot.new.up Slot.new (parameter v 0).up.up.up.up)))
  have size (k) (kn : k ∈ n) : Below M (payload (Short M n a) R k) n := by
    have km := W.down hn.1 kn
    obtain ⟨Y,hy⟩ := W.power km
    have pm := payload_mem' W sm rm km
    let U := ZFSet.sep (fun x => ∃ y ∈ k, pair x y ∈ F) a
    have p := two fm km
    have um : U ∈ M := sep_mem W ha p _ (Test.someIn W (parameter p 1)
      (Test.edge W input.up Slot.new (parameter p 0).up))
    have bu : Below M U k := by
      refine thin_relation W um (indexed_part W hn reg.1.1 kn) fm ?_ fn.2
      exact fun _ h => (mem_sep.mp h).2
    obtain ⟨J,hj⟩ := W.power um
    have sub : payload (Short M n a) R k ⊆ J := by
      intro x h
      obtain ⟨s,e⟩ := payload_iff.mp h
      exact (hj.2 _).mpr ⟨(short_iff.mp s).2.1,fun _ l =>
        mem_sep.mpr ⟨(short_iff.mp s).1 l,(rel_pair.mp e).2.2 _ l⟩⟩
    exact compose_injections W pm hy.1 hn.1
      (restrict_below W pm hj.1 hy.1 sub (power_inj W um km hj hy bu))
      (local_power W H hn reg dn hi kn hy)

  have l := join_family W H hn hn idx rm size
  refine restrict_below W sm (collect_mem W sm hn.1 rm) hn.1 ?_
    (compose_injections W (collect_mem W sm hn.1 rm) (W.prod hn.1 hn.1)
      hn.1 l (square W H hn reg dn hi))
  intro x hx
  obtain ⟨sub,m,s⟩ := short_iff.mp hx
  obtain ⟨k,hk,w⟩ := press W hn.1 hn reg.1.1 reg.2 ⟨_,dn⟩ m s fm
    (fun _ u _ _ _ _ e t => (fn.1.2 _ (sub u)).unique e t)
  refine collect_iff.mpr ⟨hx,k,hk,rel_pair.mpr ⟨hk,hx,?_⟩⟩
  intro d u
  obtain ⟨y,e,_⟩ := fn.1.2 _ (sub u)
  exact ⟨y,w _ u _ (pair_mem_prod.mp (fn.1.1 e)).2 e,e⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
