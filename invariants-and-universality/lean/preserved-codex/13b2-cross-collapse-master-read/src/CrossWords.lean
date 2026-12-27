import CrossConditions
/-! Enlarging the real space preserves and reflects tests on a fixed
old stem. The bounded input-word hypothesis is derived, not postulated. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {c s t H i k a b x y : V.obj}

def Scoped (V : ZFCModel.{0}) (c s : V.obj) :=
  ∀ i k u v, Row V s i k u v → V.mem u c ∧ V.mem v c

theorem tag_fields (V : ZFCModel.{0}) (i k u v j n a b : V.obj)
    (h : tag V i k u v = tag V j n a b) : i = j ∧ k = n ∧ u = a ∧ v = b := by
  have h₁ := ordered_inj (M := V) h
  have h₂ := ordered_inj (M := V) h₁.2
  exact ⟨h₁.1,h₂.1,ordered_inj (M := V) h₂.2⟩

theorem scoped_tags {T : V.obj} (b : Tags V V.omega c T) (sub : V.sub s T) :
    Scoped V c s := by
  intro i k u v h
  obtain ⟨j,n,a,d,_,_,ha,hd,t⟩ := (b _).mp (sub _ h)
  obtain ⟨_,_,rfl,rfl⟩ := tag_fields V _ _ _ _ _ _ _ _ t
  exact ⟨ha,hd⟩

theorem old_words (e : Inclusion M V) {k a : V.obj} (h : V.mem k V.omega) (sub : V.sub a k) :
    V.mem a (e.j (C M)) := by
  rw [← e.natural] at h
  obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp h
  obtain ⟨u,hu,rfl⟩ := FirstTrace.finite_word_in e hn sub
  exact (e.mem _ _).mpr (bits_in ((M.laws.power_spec _ _).mpr hu) hn)

theorem old_space (e : Inclusion M V) : V.sub (e.j (C M)) (C V) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := (e.members _ _).mp hz
  exact (FirstTrace.lift_real e _).mpr hu

theorem widen_term (e : Inclusion M V) (b : Scoped V (e.j (C M)) s)
    (hk : V.mem k V.omega) (h : Term V V.omega (e.j (C M)) s i k) :
    Term V V.omega (C V) s i k := by
  have sub := old_space e
  refine ⟨?_,?_,?_⟩
  · intro m hm u _ v _ r
    obtain ⟨hu,hv⟩ := b _ _ _ _ r
    exact h.1 _ hm _ hu _ hv r
  · intro u _ hu
    obtain ⟨v,hv,r,l⟩ := h.2.1 u (old_words e hk hu) hu
    exact ⟨_,sub _ hv,r,fun d _ t => l _ (b _ _ _ _ t).2 t⟩
  · intro j hj
    obtain ⟨u,hu,v,hv,d,hd,f,hf,r⟩ := h.2.2 j hj
    exact ⟨_,sub _ hu,_,sub _ hv,_,sub _ hd,_,sub _ hf,r⟩

theorem widen_stem (e : Inclusion M V) (b : Scoped V (e.j (C M)) s)
    (h : Stem V V.omega (e.j (C M)) s) : Stem V V.omega (C V) s := by
  obtain ⟨l,hl,u,v⟩ := h
  refine ⟨l,hl,?_,?_⟩
  · intro j hj
    obtain ⟨n,hn,t⟩ := u _ hj
    exact ⟨n,hn,widen_term e b hn t⟩
  · intro j hj n hn a _ d _ r
    obtain ⟨ha,hd⟩ := b _ _ _ _ r
    exact v _ hj _ hn _ ha _ hd r

theorem widen_out (b : Scoped V c s) (sub : V.sub c (C V)) :
    Out V V.omega (C V) s i x y ↔ Out V V.omega c s i x y := by
  constructor
  · rintro ⟨_,k,hk,u,_,r,m⟩
    obtain ⟨hu,hy⟩ := b _ _ _ _ r
    exact ⟨hy,k,hk,u,hu,r,m⟩
  · rintro ⟨hy,k,hk,u,hu,r,m⟩
    exact ⟨sub _ hy,k,hk,u,sub _ hu,r,m⟩

theorem widen_tests (b : Scoped V c s) (d : Scoped V c t) (sub : V.sub c (C V)) :
    Tests V V.omega (C V) s t x y ↔ Tests V V.omega c s t x y := by
  have active (i) : Active V V.omega (C V) t i x ↔ Active V V.omega c t i x := by
    constructor
    · rintro ⟨v,_,h⟩
      have k := (widen_out d sub).mp h
      exact ⟨_,k.1,k⟩
    · rintro ⟨v,hv,h⟩
      exact ⟨_,sub _ hv,(widen_out d sub).mpr h⟩
  constructor
  · intro h i hi no v hv o
    exact h _ hi (fun a => no ((active _).mp a)) _ (sub _ hv) ((widen_out b sub).mpr o)
  · intro h i hi no v _ o
    have k := (widen_out b sub).mp o
    exact h _ hi (fun a => no ((active _).mpr a)) _ k.1 k

end IU13B2.Dyadic.Cross
