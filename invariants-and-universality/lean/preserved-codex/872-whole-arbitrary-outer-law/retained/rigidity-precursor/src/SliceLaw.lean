import SliceFair
namespace IU872.ZF.To823
open IU823FO
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4500
variable {D q L b f g W F u x y : X} {r : Real (face z)}

theorem read_spec {A B G i : X} (f : z.ops.IsFun G A B) (e : E i A) :
    E (read (face z) G i) B ∧ z.ops.App G i (read (face z) G i) := by
  obtain ⟨_,v,r',_⟩ := f.2 _ e
  rw [read_app z f r']
  exact ⟨v,r'⟩

theorem quotient_real (d : z.model.Degrees D q L) :
    ∃ Q, IU881.Maps (face z) (z.ops.pow z.ops.N) D Q ∧
      (∀ v, E v D → ∃ r : Real (face z), read (face z) Q r.v = v) ∧
      ∀ r t, Reads z r t → z.ops.App q t (read (face z) Q r.v) := by
  obtain ⟨T,hT,onto,c⟩ := graph_transport z
  let p := fun a v => ∃ t, z.ops.App T a t ∧ z.ops.App q t v
  have total (a) (ha : E a (z.ops.pow z.ops.N)) :
      ∃ v, E v D ∧ p a v ∧ ∀ w, E w D → p a w → w = v := by
    obtain ⟨t,ht,at',ut⟩ := hT.1.2 _ ha
    obtain ⟨v,hv,tv,uv⟩ := d.cover.1.2 _ ht
    refine ⟨v,hv,⟨t,at',tv⟩,?_⟩
    rintro w _ ⟨s,as',sw⟩
    exact uv w (ut _ as' ▸ sw)
  obtain ⟨Q,fQ,eq⟩ := z.model.function _ _ p (by unfold p; zf_form) total
  refine ⟨Q,(maps_iff_fun z _ _ _).mpr fQ,?_,?_⟩
  · intro v hv
    obtain ⟨t,ht,tv⟩ := d.cover.2 _ hv
    obtain ⟨a,at'⟩ := onto _ ht
    have ha := (z.model.app_mem hT.1 at').1
    exact ⟨⟨a,z.model.pow.mp ha⟩,read_app z fQ ((eq _ _).mpr ⟨ha,hv,t,at',tv⟩)⟩
  · intro r t rt
    have at' := (c _ _).mpr (reads_graph z rt)
    obtain ⟨v,hv,tv,_⟩ := d.cover.1.2 _ rt.1
    have a := (eq _ _).mpr ⟨z.model.pow.mpr r.sub,hv,t,at',tv⟩
    rw [read_app z fQ a]
    exact tv

theorem reading_full (a : z.model.SingleReading D q L b f g W F) :
    z.model.TapeFull (fun x => ∀ u v, z.ops.App f x u →
      z.ops.App g u v → ¬ z.ops.App L u v) := by
  intro k hk
  obtain ⟨O,cap,ok,_⟩ := a.regular.pieces k hk
  refine ⟨O,cap,?_⟩
  intro x hx out u v xu uv
  obtain ⟨w,_,xw,_⟩ := a.regular.ff.2 _ (ok _ hx out)
  obtain ⟨u',v',xu',uv',miss,_⟩ := a.exact_list _ _ xw
  obtain rfl := z.model.app_unique a.input xu xu'
  obtain rfl := z.model.app_unique a.output uv uv'
  exact miss

/-- All tests are now the public outer-null-complement law, on one
internal quotient graph onto the original degrees.  No identification
with the total-table quotient or its order is used here. -/
theorem marked_fair_slice (d : z.model.Degrees D q L) (bad : z.model.MarkGap D q L) :
    ∃ (a : Real (face z)) (Q g : X),
      IU881.Maps (face z) (z.ops.pow z.ops.N) D Q ∧
      (∀ v, E v D → ∃ r : Real (face z), read (face z) Q r.v = v) ∧
      (∀ r t, Reads z r t → z.ops.App q t (read (face z) Q r.v)) ∧
      IU881.Maps (face z) D D g ∧
      (∀ v, IU881.Fair (face z) (fun r =>
        read (face z) g (read (face z) Q (IU823FO.join a r).v) ≠ v)) ∧
      IU881.Fair (face z) (fun r =>
        ¬ z.ops.App L (read (face z) Q (IU823FO.join a r).v)
          (read (face z) g (read (face z) Q (IU823FO.join a r).v))) := by
  obtain ⟨b,f,g,W,F,_,_,_,_,_,_,_,s,_⟩ := bad
  obtain ⟨a,ab⟩ := tape_real z s.base
  obtain ⟨Q,m,onto,c⟩ := quotient_real z d
  let input := fun r : Real (face z) => read (face z) Q (IU823FO.join a r).v
  have valAt (r : Real (face z)) (t) (rt : Reads z r t) :
      z.ops.App f t (input r) ∧ E (read (face z) g (input r)) D ∧
        z.ops.App g (input r) (read (face z) g (input r)) := by
    obtain ⟨y,hy,flat⟩ := z.model.join_tapes ab.1 rt.1
    have qy := c _ _ (reads_join z ab rt hy flat)
    exact ⟨(z.model.marked_join_degree d s rt.1 hy flat).mp qy,
      read_spec z s.output (z.model.app_mem d.cover.1 qy).2⟩
  have full := reading_full z s
  refine ⟨a,Q,g,m,onto,c,(maps_iff_fun z _ _ _).mpr s.output,?_,?_⟩
  · intro v
    by_cases hv : E v D
    · apply fair_of_full z (s.diffuse v hv)
      intro r t rt h eq
      obtain ⟨p,_,q'⟩ := valAt r t rt
      exact h _ p (eq ▸ q')
    · apply fair_of_full z full
      intro r t rt _ eq
      exact hv (eq ▸ (valAt r t rt).2.1)
  · apply fair_of_full z full
    intro r t rt h
    obtain ⟨p,_,q'⟩ := valAt r t rt
    exact h _ _ p q'
end
end IU872.ZF.To823
