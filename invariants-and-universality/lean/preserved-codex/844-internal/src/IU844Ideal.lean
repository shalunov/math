import IU844Graphs

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w Y τ a b d c q : M}
set_option maxHeartbeats 3600000

namespace FullLaw

theorem empty_null (h : FullLaw w Y τ) (ea : EmptySet a) : Null τ a := by
  obtain ⟨D,hD,hμ⟩ := h
  have ha := (hD a).2 (fun x hx => absurd hx (ea x))
  obtain ⟨v,hv⟩ := hμ.2.1.total ha
  exact ⟨v,hv,hμ.2.2.2.1 a v ea hv⟩

theorem union_null (h : FullLaw w Y τ) (zf : ZF M)
    (ha : Null τ a) (hb : Null τ b) (hu : Union a b d) : Null τ d := by
  obtain ⟨D,hD,hμ⟩ := h
  have hfull : FullLaw w Y τ := ⟨D,hD,hμ⟩
  obtain ⟨x,hx,ex⟩ := ha
  have aD := hμ.2.1.domain hx
  have aY := (hD a).1 aD
  have bY := (hD b).1 (hμ.2.1.domain hb.choose_spec.1)
  obtain ⟨e,he⟩ := zf.diff b a
  have eb : Sub e b := fun i hi => ((he i).1 hi).1
  obtain ⟨y,hy,ey⟩ := hfull.sub_null zf eb bY hb
  have dY : Sub d Y := fun t ht => ((hu t).1 ht).elim (aY t) (bY t)
  obtain ⟨z,hz⟩ := hμ.2.1.total ((hD d).2 dY)
  have hdisj : Disj a e := fun t ht he' => ((he t).1 he').2 ht
  have hue : Union a e d := by
    intro t
    rw [hu t,he t]
    by_cases ht : t ∈ᵐ a <;> simp only [ht, true_or, not_true, not_false_eq_true, and_true]
  have sum := hμ.2.2.2.2.1 a e d x y z aD (hμ.2.1.domain hy) hdisj hue hx hy hz
  refine ⟨z,hz,fun r hr => ?_⟩
  rcases (sum r).1 hr with h|h|⟨i,_,_,hi,_⟩
  · exact ex r h
  · exact ey r h
  · exact ex i hi

theorem increasing_null (h : FullLaw w Y τ)
    {f B : M} (hf : Graph f w) (inc : Increasing w f) (un : SeqUnion w f B)
    (hB : Sub B Y) (nil : ∀ i a, i ∈ᵐ w → App f i a → Null τ a) : Null τ B := by
  obtain ⟨D,hD,hμ⟩ := h
  have m : Maps f w D :=
    ⟨hf,fun i s hi hs => hμ.2.1.domain (nil i s hi hs).choose_spec.1⟩
  obtain ⟨v,hv⟩ := hμ.2.1.total ((hD B).2 hB)
  refine ⟨v,hv,fun r hr => ?_⟩
  obtain ⟨i,s,x,hi,hs,hx,hrx⟩ := (hμ.2.2.2.2.2 f B v m inc un hv r).1 hr
  obtain ⟨u,hu,eu⟩ := nil i s hi hs
  exact eu r (hμ.2.1.unique hx hu ▸ hrx)

/-- Continuity from below on an internal sequence of finite initial unions.
This needs no simultaneous choice of representatives or null covers. -/
theorem nullCover (h : FullLaw w Y τ) (zf : ZF M) (hw : Omega w)
    (R : M → M → Prop) (dR : Internal₂ R)
    (nil : ∀ i, i ∈ᵐ w → ∃ B, Null τ B ∧ ∀ y, y ∈ᵐ Y → R i y → y ∈ᵐ B)
    {S : M} (hS : Sub S Y) (cover : ∀ y, y ∈ᵐ S → ∃ i, i ∈ᵐ w ∧ R i y) :
    Null τ S := by
  let V := fun n y => ∃ i, i ∈ᵐ n ∧ R i y
  have dV : Internal₂ V := by
    intro α x y hx hy
    unfold V
    repeat' first | apply dR | in_step
  obtain ⟨f,hf,rep⟩ := zf.boundedGraph V w Y dV
  have read : ∀ n B, n ∈ᵐ w → App f n B → ∀ y, y ∈ᵐ B ↔ y ∈ᵐ Y ∧ V n y :=
    fun n B hn app => (rep n hn B).1 app
  have inc : Increasing w f := by
    intro i j a b hij hj ha hb y hy
    obtain ⟨hyY,k,hk,hR⟩ := (read i a (hf.domain ha) ha y).1 hy
    exact (read j b hj hb y).2 ⟨hyY,k,zf.transitiveNat hw hj i hij k hk,hR⟩
  let Good := fun i => ∀ B, App f i B → Null τ B
  have hd : PredD (fun v : Fin 1 → M => Good (v 0)) := by
    unfold Good Null EmptySet
    inside
  have ok : ∀ i, i ∈ᵐ w → Good i := by
    refine zf.indWithin hw Good hd ?_ ?_
    · intro i hi e B app
      apply h.empty_null
      intro y hy
      obtain ⟨_,j,hj,_⟩ := (read i B hi app y).1 hy
      exact e j hj
    · intro i j hi hj s ih B app
      obtain ⟨U,hU⟩ := hf.total hi
      obtain ⟨N,hN,incl⟩ := nil i hi
      obtain ⟨T,ht⟩ := zf.union₂ U N
      have nt := h.union_null zf (ih U hU) hN ht
      have tY : Sub T Y := by
        obtain ⟨D,hD,hμ⟩ := h
        exact (hD T).1 (hμ.2.1.domain nt.choose_spec.1)
      apply h.sub_null zf _ tY nt
      intro y hy
      obtain ⟨hyY,k,hk,hR⟩ := (read j B hj app y).1 hy
      apply (ht y).2
      rcases (s k).1 hk with e|e
      · exact .inl ((read i U hi hU y).2 ⟨hyY,k,e,hR⟩)
      · subst k
        exact .inr (incl y hyY hR)
  obtain ⟨U,hU⟩ := zf.sep (fun y => ∃ i, i ∈ᵐ w ∧ R i y) Y (by
    repeat' first | apply dR | in_step)
  have uy : Sub U Y := fun y hy => ((hU y).1 hy).1
  have un : SeqUnion w f U := by
    intro y
    constructor
    · intro hy
      obtain ⟨hyY,i,hi,hR⟩ := (hU y).1 hy
      obtain ⟨j,s,hj⟩ := hw.1.2 i hi
      obtain ⟨B,app⟩ := hf.total hj
      exact ⟨j,B,hj,app,(read j B hj app y).2 ⟨hyY,i,s.mem,hR⟩⟩
    · rintro ⟨j,B,hj,app,hy⟩
      obtain ⟨hyY,i,hi,hR⟩ := (read j B hj app y).1 hy
      exact (hU y).2 ⟨hyY,i,zf.natSub hw hj i hi,hR⟩
  exact h.sub_null zf (fun y hy => (hU y).2 ⟨hS y hy,cover y hy⟩) uy
    (h.increasing_null hf inc un uy (fun i _ hi => ok i hi _))

end FullLaw

theorem Small.cover (zf : ZF M) (hw : Omega w) (hq : Maps q c Y) (h : FullLaw w Y τ)
    (R : M → M → Prop) (dR : Internal₂ R)
    (nil : ∀ i, i ∈ᵐ w → ∃ A, Small q τ A ∧ ∀ t, t ∈ᵐ c → R i t → t ∈ᵐ A)
    {B : M} (hb : Sub B c) (cover : ∀ t, t ∈ᵐ B → ∃ i, i ∈ᵐ w ∧ R i t) :
    Small q τ B := by
  obtain ⟨b,ib⟩ := zf.image hq B
  let T := fun i y => ∃ t, t ∈ᵐ c ∧ App q t y ∧ R i t
  have dT : Internal₂ T := by
    intro α x y hx hy
    unfold T
    repeat' first | apply dR | in_step
  refine ⟨b,ib,h.nullCover zf hw T dT ?_ (Image.subset hq ib) ?_⟩
  · intro i hi
    obtain ⟨A,⟨a,ia,na⟩,hA⟩ := nil i hi
    refine ⟨a,na,?_⟩
    rintro y _ ⟨t,ht,hq',r⟩
    exact (ia y).2 ⟨t,hA t ht r,hq'⟩
  · intro y hy
    obtain ⟨t,ht,hq'⟩ := (ib y).1 hy
    obtain ⟨i,hi,r⟩ := cover t ht
    exact ⟨i,hi,t,hb t ht,hq',r⟩

theorem Small.union_cover (zf : ZF M) (hq : Maps q c Y) (h : FullLaw w Y τ)
    (ha : Small q τ a) (hb : Small q τ b) (hd : ∀ x, x ∈ᵐ d → x ∈ᵐ a ∨ x ∈ᵐ b) :
    Small q τ d := by
  obtain ⟨U,hu⟩ := zf.union₂ a b
  refine Small.mono (B := U) ?_ zf hq h (fun x hx => (hu x).2 (hd x hx))
  obtain ⟨A,ia,na⟩ := ha
  obtain ⟨B,ib,nb⟩ := hb
  obtain ⟨V,hv⟩ := zf.union₂ A B
  refine ⟨V,?_,h.union_null zf na nb hv⟩
  intro y
  rw [hv y,ia y,ib y]
  constructor
  · rintro (⟨x,hx,hy⟩|⟨x,hx,hy⟩)
    · exact ⟨x,(hu x).2 (.inl hx),hy⟩
    · exact ⟨x,(hu x).2 (.inr hx),hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ((hu x).1 hx).elim (fun k => .inl ⟨x,k,hy⟩) (fun k => .inr ⟨x,k,hy⟩)

end IU844
