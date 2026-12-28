import IU1772ThinMatch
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


theorem distinct_profiles (ot : OrdinalSet t) (u : U = collect e k A)
    (pi : i ∈ payload t (pioneers t e A L) k)
    (pj : j ∈ payload t (pioneers t e A L) k)
    (di : describe N A L k U i d) (dj : describe N A L k U j d) : i = j := by
  subst U
  obtain ⟨a,_,g,_,rfl,qi⟩ := di
  have qj := (split_iff.mp dj).2.2
  have m : MatchAt e A L k i j := fun x h =>
    ⟨(qi _ h).1.symm.trans (qj _ h).1,fun y l =>
      ((qi _ h).2 y l).symm.trans ((qj _ h).2 y l)⟩
  obtain ⟨it,r⟩ := payload_iff.mp pi
  obtain ⟨jt,s⟩ := payload_iff.mp pj
  rcases ot.2.2 _ it _ jt with h|h|h
  · exact ((rel_pair.mp s).2.2 _ h (mates m (fun _ _ =>
      ⟨Iff.rfl,fun _ _ => Iff.rfl⟩))).elim
  · exact h
  exact ((rel_pair.mp r).2.2 _ h m).elim

theorem describe_total (W : Space M) (sub : M ⊆ N) (hn : n ∈ M)
    (um : U ∈ M) (km : k ∈ M) (bm : b ∈ M) (gm : g ∈ M)
    (sm : SmallIn M n b) (sg : SmallIn M n g)
    (r : ∀ x ∈ U, x ∈ b ↔ pair i x ∈ A)
    (s : ∀ x ∈ U, ∀ y ∈ k, pair x y ∈ g ↔ pair i (pair x y) ∈ L) :
    ∃ d ∈ profiles M n U k, describe N A L k U i d := by
  have ab := inter_mem W bm um
  have fg := inter_mem W gm (W.prod um km)
  refine ⟨pair (b ∩ U) (g ∩ prod U k),pair_mem_prod.mpr
    ⟨short_iff.mpr ⟨fun _ l => (mem_inter.mp l).2,ab,
      small_sub W hn sm ab (fun _ l => (mem_inter.mp l).1)⟩,
    short_iff.mpr ⟨fun _ l => (mem_inter.mp l).2,fg,
      small_sub W hn sg fg (fun _ l => (mem_inter.mp l).1)⟩⟩,
    split_iff.mpr ⟨sub ab,sub fg,?_⟩⟩
  exact fun x h => ⟨mem_inter.trans ((and_iff_left h).trans (r x h)),fun y l =>
    mem_inter.trans ((and_iff_left (pair_mem_prod.mpr ⟨h,l⟩)).trans (s _ h _ l))⟩

theorem pioneer_bound (W : Space N) (ht : Indexed N t) (rt : Regular N t)
    (nt : n ∈ t) (kt : k ∈ t) (em : e ∈ N) (am : A ∈ N) (lm : L ∈ N)
    (u : U = collect e k A) (um : U ∈ N) (hm : H ∈ N) (l : Below N H n)
    (f : ∀ i ∈ t, ∃ d ∈ H, describe N A L k U i d) :
    ∃ v ∈ t, Bounds t (pioneers t e A L) k v := by
  have km := W.down ht.1 kt
  have im := payload_mem' W ht.1 (pioneers_mem W ht.1 em am lm) km
  have hn := indexed_part W ht rt.1.1 nt
  have idx : Indexed N H := by
    obtain ⟨d,m,o,p⟩ := hn.2
    exact ⟨hm,d,m,o,compose_injections W hm hn.1 m l p⟩
  have r := describe_mem W im hm am lm km um
  have b := thin_relation W im idx r (by
    intro i h
    obtain ⟨d,p,g⟩ := f _ (payload_iff.mp h).1
    exact ⟨d,p,rel_pair.mpr ⟨h,p,g⟩⟩)
    (fun _ _ _ x y => distinct_profiles rt.1.1 u (rel_pair.mp x).1 (rel_pair.mp y).1
      (rel_pair.mp x).2.2 (rel_pair.mp y).2.2)
  obtain ⟨v,h,g⟩ := small_bound W ht rt im (fun _ l => (payload_iff.mp l).1)
    ⟨_,nt,rt.1.1.sub nt,compose_injections W im hm hn.1 b l⟩
  exact ⟨v,h,fun y r s => g (payload_iff.mpr ⟨r,s⟩)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
