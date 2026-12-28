import IU13BNativeMSLabelCoherence
import IU13B1Sizes

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem finite_word_into_product {n D X Y P : M.obj}
    (x : ∀ t, M.mem t X ↔ M.Map t n D)
    (y : ∀ t, M.mem t Y ↔ M.Map t (M.succ n) D)
    (prod : M.Product X D P) : M.AtMost Y P := by
  obtain ⟨R,r⟩ := M.relate Y P (push X (push n (M.env D)))
    (fun s => ∃ a b, s 1 = M.ordered a b ∧ M.mem a (s 2) ∧ M.mem b (s 4) ∧
      AppendAt M (s 3) a b (s 0)) (by unfold AppendAt; sets16410)
  change M.Rel Y P R (fun t z => ∃ a b, z = M.ordered a b ∧ M.mem a X ∧ M.mem b D ∧
    AppendAt M n a b t) at r
  obtain ⟨m,read⟩ := r.map (by
    intro t ty
    have tm := (y t).mp ty
    obtain ⟨a,am,at'⟩ := exact_prefix_graph tm
    have ax := (x a).mpr am
    have bt := tm.2 _ ((M.mem_succ _ _).mpr (.inr rfl))
    refine ⟨_,(prod _).mpr ⟨_,_,ax,bt.1,rfl⟩,⟨_,_,rfl,ax,bt.1,at',bt.2⟩,?_⟩
    rintro q _ ⟨a',b',rfl,a'x,_,ap⟩
    have am' := (x _).mp a'x
    have ea : a' = a := model_word_eq_of_eval am' am (fun i hi =>
      (map_at tm (ap.1 _ (am'.2 _ hi).2)).symm.trans (map_at tm (at' _ (am.2 _ hi).2)))
    exact congrArg₂ M.ordered ea (map_at tm ap.2).symm)
  refine ⟨R,m,fun a b ay by' eq => ?_⟩
  obtain ⟨c,z,p,cx,_,az⟩ := read _ ay
  obtain ⟨c',z',p',_,_,bz⟩ := read _ by'
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (p.symm.trans (eq.trans p'))
  exact appendAt_unique ((y _).mp ay) ((y _).mp by') ((x _).mp cx) az bz

theorem all_finite_words_small {κ D : M.obj} (o : M.Ordinal κ) (w : M.mem M.omega κ)
    (sm : Small M κ D) :
    ∀ n, M.mem n M.omega → ∀ X, (∀ t, M.mem t X ↔ M.Map t n D) → Small M κ X := by
  have hω : Small M κ M.omega := ⟨_,w,M.refl_bound _⟩
  obtain ⟨d,dk,di,bD,bω⟩ := common_bound o w sm hω
  have ind : ∀ n, M.mem n M.omega → ∀ X, SupportStock M n D X → M.AtMost X d := by
    refine M.induct (push D (M.env d)) (fun s => ∀ X, SupportStock M (s 0) (s 1) X →
      M.AtMost X (s 2)) (by unfold SupportStock SupportMap; sets16410) ?_ ?_
    · intro X x
      change SupportStock M M.empty D X at x
      have empty_of a (ax : M.mem a X) : a = M.empty := by
        apply M.laws.ext
        intro z
        exact ⟨fun hz => by
          obtain ⟨i,hi,rfl⟩ := (supportMap_iff.mp ((x a).mp ax)).1 _ hz
          exact (M.laws.empty_spec _ hi).elim,fun h => (M.laws.empty_spec _ h).elim⟩
      have z := M.laws.infinity.1.1
      obtain ⟨I,im,inj⟩ := bω
      have dv := (im.2 _ z).1
      obtain ⟨R,r⟩ := M.relate X d (M.env (M.app I M.empty))
        (fun s => s 1 = s 2) (by sets16410)
      change M.Rel X d R (fun _ b => b = M.app I M.empty) at r
      obtain ⟨m,_⟩ := r.map (fun _ _ => ⟨_,dv,rfl,fun _ _ e => e⟩)
      exact ⟨R,m,fun a b ax bx _ => (empty_of _ ax).trans (empty_of _ bx).symm⟩
    · intro n nw ih X x
      change SupportStock M (M.succ n) D X at x
      obtain ⟨Y,y⟩ := M.map_space n D
      obtain ⟨P,p⟩ := M.cartesian Y D
      obtain ⟨S,s⟩ := M.cartesian d d
      have h := finite_word_into_product y (fun t => (x t).trans supportMap_iff) p
      exact IU16410.ZFCModel.trans h (IU16410.ZFCModel.trans
        (product_bound p s (ih _ (fun t => (y t).trans supportMap_iff.symm)) bD)
        (square di s))
  exact fun n nw X x => ⟨d,dk,ind _ nw _ (fun t => (x t).trans supportMap_iff.symm)⟩

end IU13B1.Large
