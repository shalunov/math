import IU841Relation
import IU822Split

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}


theorem widen {X A B : M → Prop} {f : M} (hf : fn X A f) (ab : ∀ x, A x → B x) :
    fn X B f := fn842.mp (IU842.fn.toRange (fn842.mpr hf) ab)

theorem tapePlay (h : d.Inputs K) {x : M} (hx : E x d.C) : fn d.N d.N x :=
  widen ((h.cantor x).mp hx) (natSub h.zf
    (nextN h.zf (nextN h.zf h.zf.inductiveNat.1 h.zf.one) h.zf.two))

theorem wordPrefix (h : d.Inputs K) {x n : M} (hx : E x d.C) (hn : d.N n) :
    ∃ s, fn (el n) (el d.b) s ∧ sub s x := by
  have fx := (h.cantor x).mp hx
  obtain ⟨s,hs,e⟩ := collect h.zf n (el d.b) (ap x)
    (fun hi hb => Form.apDef (Form.param _) hi hb)
    (fun i hi => (fn842.mpr fx).2 i (natSub h.zf hn i hi))
    (fun _ _ _ t => (apTyped fx.1 t).2)
  refine ⟨s,hs,?_⟩
  intro p hp
  obtain ⟨i,y,_,_,op⟩ := hs.1 p hp
  obtain ⟨q,hq,oq⟩ := ((e i y).mp ⟨p,hp,op⟩).2
  exact h.zf.pairUnique oq op ▸ hq

theorem extendWord (h : d.Inputs K) {s n : M} (hn : d.N n) (hs : fn (el n) (el d.b) s) :
    ∃ x, E x d.C ∧ sub s x := by
  let R (i y : M) := ap s i y ∨ (¬ E i n ∧ y = d.z)
  have hd : Binary R := fun hi hy => Form.either (Form.apDef (Form.param _) hi hy)
    (Form.both (Form.neg (Form.mem hi (Form.param _))) (Form.equal hy (Form.param _)))
  obtain ⟨x,fx,ex⟩ := collect h.zf d.w (el d.b) R hd (by
    intro i _
    by_cases hi : E i n
    · obtain ⟨y,hy,u⟩ := (fn842.mpr hs).2 i hi
      exact ⟨y,.inl hy,fun _ v => u _ (v.resolve_right fun t => t.1 hi)⟩
    · exact ⟨d.z,.inr ⟨hi,rfl⟩,fun y v =>
        (v.resolve_left fun t => hi (apTyped hs.1 t).1).2⟩) (by
    rintro i y _ (hy|⟨_,rfl⟩)
    · exact (apTyped hs.1 hy).2
    · exact (bit h.zf _).mpr (.inl rfl))
  refine ⟨x,(h.cantor _).mpr fx,?_⟩
  intro p hp
  obtain ⟨i,y,hi,_,op⟩ := hs.1 p hp
  have ni : d.N i := natSub h.zf hn i hi
  obtain ⟨q,hq,oq⟩ := (ex i y).mpr ⟨ni,.inl ⟨p,hp,op⟩⟩
  exact h.zf.pairUnique oq op ▸ hq

theorem prefixAgrees (h : d.Inputs K) {s x n y : M} (hx : E x d.C)
    (hs : fn (el n) (el d.b) s) (sx : sub s x) (hy : E y d.C) :
    sub s y ↔ IU822Internal.DiagProb.agrees y x n := by
  have eq : ∀ i, E i n → ∀ b, ap s i b ↔ ap x i b := by
    intro i hi b
    refine ⟨apSub sx,fun xb => ?_⟩
    obtain ⟨a,⟨_,sa⟩,_⟩ := hs.2 i hi
    exact apUnique ((h.cantor _).mp hx) (apSub sx sa) xb ▸ sa
  unfold IU822Internal.DiagProb.agrees
  simp only [memDef,app822]
  constructor
  · intro sy i hi b
    refine ⟨fun yb => ?_,fun xb => apSub sy ((eq i hi b).mpr xb)⟩
    obtain ⟨a,⟨_,sa⟩,_⟩ := hs.2 i hi
    exact apUnique ((h.cantor _).mp hy) (apSub sy sa) yb ▸ apSub sx sa
  · intro ag p hp
    obtain ⟨i,a,hi,_,op⟩ := hs.1 p hp
    obtain ⟨q,hq,oq⟩ := (ag i hi a).mpr ((eq i hi a).mp ⟨p,hp,op⟩)
    exact h.zf.pairUnique oq op ▸ hq

theorem splitWeave (h : d.Inputs K) {x : M} (hx : E x d.C) :
    ∃ a b, E a d.C ∧ E b d.C ∧ weave d a b x := by
  obtain ⟨a,b,_,ba,bb,g⟩ := IU822Internal.zf_split (zf822 h.zf) ((binary822 h _).mpr hx)
  refine ⟨a,b,(binary822 h _).mp ba,(binary822 h _).mp bb,?_⟩
  intro i v
  by_cases hi : d.N i
  · obtain ⟨k,l,al,el⟩ := position h.zf hi
    obtain ⟨e,o,he,so,eval⟩ := g k ((nat822 h.zf _).mpr al.1)
    obtain rfl := addUnique h.zf al ((add822 h.zf _ _ _).mp he)
    simp only [app822] at eval
    rcases el with rfl | si
    · exact (eval v).1.trans (evenLetter h.zf al _ _ _).symm
    · obtain rfl := h.zf.unique ((succ822 _ _).mp so) si
      exact (eval v).2.trans (oddLetter h.zf al si _ _ _).symm
  · refine iff_of_false (fun t => hi (apTyped ((h.cantor _).mp hx).1 t).1) ?_
    rintro ⟨k,l,al,⟨rfl,_⟩|⟨s,_⟩⟩
    · exact hi al.2.2.1
    · exact hi (nextN h.zf al.2.2.1 s)

theorem split (h : d.Inputs K) : ∃ p r, d.evenOdd p r := by
  let A (x a : M) := E a d.C ∧ ∃ b, E b d.C ∧ weave d a b x
  let B (x b : M) := E b d.C ∧ ∃ a, E a d.C ∧ weave d a b x
  have da : Binary A := by
    intro α x y hx hy
    apply Form.both (Form.mem hy (Form.param _))
    apply Form.ex
    exact Form.both (Form.mem (Form.varAt _) (Form.param _))
      (weaveDef d (Form.liftV hy) (Form.varAt _) (Form.liftV hx))
  have db : Binary B := by
    intro α x y hx hy
    apply Form.both (Form.mem hy (Form.param _))
    apply Form.ex
    exact Form.both (Form.mem (Form.varAt _) (Form.param _))
      (weaveDef d (Form.varAt _) (Form.liftV hy) (Form.liftV hx))
  obtain ⟨p,fp,ep⟩ := collect h.zf d.C (el d.C) A da (by
    intro x hx
    obtain ⟨a,b,ha,hb,w⟩ := splitWeave h hx
    refine ⟨a,⟨ha,b,hb,w⟩,?_⟩
    rintro u ⟨hu,v,hv,w'⟩
    exact (weaveInjective h.zf (tapePlay h hu) (tapePlay h hv)
      (tapePlay h ha) (tapePlay h hb) w' w).1) (fun _ _ _ t => t.1)
  obtain ⟨r,fr,er⟩ := collect h.zf d.C (el d.C) B db (by
    intro x hx
    obtain ⟨a,b,ha,hb,w⟩ := splitWeave h hx
    refine ⟨b,⟨hb,a,ha,w⟩,?_⟩
    rintro v ⟨hv,u,hu,w'⟩
    exact (weaveInjective h.zf (tapePlay h hu) (tapePlay h hv)
      (tapePlay h ha) (tapePlay h hb) w' w).2) (fun _ _ _ t => t.1)
  refine ⟨p,r,fp,fr,?_⟩
  intro x s t ps rt i j k a sk b
  obtain ⟨_,_,v,_,w⟩ := (ep _ _).mp ps
  obtain ⟨_,_,u,_,w'⟩ := (er _ _).mp rt
  exact ⟨((w j b).trans (evenLetter h.zf a _ _ _)).symm,
    ((w' k b).trans (oddLetter h.zf a sk _ _ _)).symm⟩
end IU841.Link
