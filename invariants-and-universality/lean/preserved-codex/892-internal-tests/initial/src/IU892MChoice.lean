import IU892MGraphs

/-! InvariantChoice, lines 122–127. I names the index on move zero.
II's stream must belong to that section. The extracted sequence itself
is a member of the model, built using only formula separation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

variable {w c r s A : M}

theorem choose_streams (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hr : PowerOf r w w) (hA : ∀ i, i ∈ₘ w → ∃ y, y ∈ₘ r ∧ Get A i y) :
    ∃ f, MapTo f w r ∧ ∀ i y, Get f i y → Get A i y := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨p,hp⟩ := Z.product r r
  obtain ⟨a,ha,game⟩ := Z.relation hp
    (fun e => ¬ ∃ i, Get (e fstV) (e (par z)) i ∧ Get (e (par A)) i (e sndV))
    (by apply D.neg; apply D.ex; apply D.conj; apply D.Get; apply D.Get)
  change ∀ x y, Get a x y ↔ x ∈ₘ r ∧ y ∈ₘ r ∧ ¬ ∃ i, Get x z i ∧ Get A i y at game
  rcases ad r p a hr hp ha with ⟨F,hF,hwin⟩ | ⟨G,hG,hwin⟩
  · obtain ⟨k,⟨hk,_⟩,_⟩ := Z.constScript hzw
    obtain ⟨x,hx⟩ := hF.1.total ((hr k).mpr hk)
    have hxr := (hr x).mp (hF.1.range hx)
    obtain ⟨i,hi⟩ := hxr.total hzw
    obtain ⟨y,hy,hiy⟩ := hA _ (hxr.range hi)
    obtain ⟨x',hx'⟩ := hF.1.total hy
    obtain ⟨j,hj⟩ := ((hr x').mp (hF.1.range hx')).total hzw
    have e : i = j := hF.2 k y x x' z hx hx' hzw
      (fun d hd => (hz d hd).elim) i j hi hj
    subst j
    exact (((game x' y).mp (hwin _ _ hx')).2.2 ⟨i,hj,hiy⟩).elim
  · let P : Env2 M → Prop := fun e => ∃ x, x ∈ₘ e (par r) ∧
      ConstScript x (e (par w)) (e fstV) ∧ Get (e (par G)) x (e sndV)
    have dP : D P := by
      unfold P
      apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.ConstScript; apply D.Get
    have total (i : M) (hi : i ∈ₘ w) : ∃! y, y ∈ₘ r ∧ P (put i y) := by
      obtain ⟨x,⟨hx,hc⟩,hu⟩ := Z.constScript hi
      obtain ⟨y,hy⟩ := hG.1.total ((hr x).mpr hx)
      refine ⟨y,⟨hG.1.range hy,x,(hr x).mpr hx,hc,hy⟩,?_⟩
      rintro y' ⟨_,x',hx',hc',hy'⟩
      have e : x' = x := hu x' ⟨(hr _).mp hx',hc'⟩
      subst x'
      exact hG.1.single hy' hy
    obtain ⟨f,hf,h⟩ := Z.makeMap w r P dP total
    refine ⟨f,hf,fun i y e => ?_⟩
    obtain ⟨x,hx,hc,hy⟩ := h i y e
    by_contra hn
    apply hwin x y hy
    refine (game x y).mpr ⟨hx,hf.range e,?_⟩
    rintro ⟨j,hj,hjy⟩
    have eq : j = i := ((hr x).mp hx).single hj (hc z hzw)
    subst j
    exact hn hjy

theorem Binary.subOmega (Z : ZF M) {b : M} (hb : Binary b) (hw : Omega w) : Sub b w := by
  obtain ⟨z,o,hz,ho,hb⟩ := hb
  obtain ⟨y,hy,hyw⟩ := hw.1.1
  have e := Z.uniqEmpty hy hz
  subst y
  intro i hi
  rcases (hb i).mp hi with h | rfl
  · rcases (ho i).mp h with h | rfl
    · exact (hz i h).elim
    · exact hyw
  · exact hw.1.2 z _ hyw ho

theorem choose_reals (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hA : ∀ i, i ∈ₘ w → ∃ y, y ∈ₘ c ∧ Get A i y) :
    ∃ f, MapTo f w c ∧ ∀ i y, Get f i y → Get A i y := by
  obtain ⟨b,hb,hc⟩ := hc
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product w c
  obtain ⟨B,_,hB⟩ := Z.relation hp (fun e => Get (e (par A)) (e fstV) (e sndV)) (by apply D.Get)
  change ∀ i y, Get B i y ↔ i ∈ₘ w ∧ y ∈ₘ c ∧ Get A i y at hB
  have h (i : M) (hi : i ∈ₘ w) : ∃ y, y ∈ₘ r ∧ Get B i y := by
    obtain ⟨y,hy,he⟩ := hA i hi
    have hmap := (hc y).mp hy
    exact ⟨y,(hr y).mpr ⟨hmap.1,fun j k g => hb.subOmega Z hw k (hmap.range g)⟩,
      (hB i y).mpr ⟨hi,hy,he⟩⟩
  obtain ⟨f,hf,he⟩ := choose_streams Z hw ad hr h
  exact ⟨f,⟨hf.1,fun i y e => ((hB i y).mp (he i y e)).2.1⟩,
    fun i y e => ((hB i y).mp (he i y e)).2.2⟩

#check choose_streams
#check choose_reals
#print axioms choose_streams
#print axioms choose_reals
end IU.SmallTests
