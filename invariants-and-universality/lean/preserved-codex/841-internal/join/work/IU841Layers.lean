import IU841Summed
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}


structure Layers (h : d.Inputs K) (X L f : M) (n : NatI h.zf)
    (u : NatI h.zf → Money h.zf) : Prop where
  trace : tracked h.zf u
  value : ∀ i : NatI h.zf, ∃ x, read L (layer X f n.val i.val) x ∧ matchCut d x (u i).val

theorem layers (h : d.Inputs K) (l : d.law (allY X) L) (f : M) (n : NatI h.zf) :
    ∃ u, Layers h X L f n u := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let R (i x : M) := ∃ a, (∀ t, IU842.e t a ↔ IU842.e t X ∧ ∃ y b,
    IU842.G f t y ∧ IU842.G y n.val b ∧ IU842.e i b) ∧ IU842.G L a x
  obtain ⟨p,fp,ep⟩ := z.assign d.w R (by fm) d.num (by
    intro i _
    obtain ⟨a,ea⟩ := h.layerSet X f n.val i
    have ax : sub a X := fun _ t => ((ea _).mp t).1
    obtain ⟨x,⟨_,ax'⟩,_⟩ := l.1.2 a ax
    refine ⟨x,⟨a,ea,ax'⟩,?_⟩
    rintro y ⟨b,eb,by'⟩
    obtain rfl := h.zf.unique eb ea
    exact apUnique l.1 by' ax') (fun _ _ _ q => (apTyped l.1.1 q.choose_spec.2).2)
  obtain ⟨g,cg⟩ := toCuts h (IU842.named.ofSet d.w) (fn842.mp fp)
  let u (i : NatI h.zf) := IU842.mass z g i.val
  have eg (i : NatI h.zf) : ap g i.val (u i).val := by
    unfold u IU842.mass
    obtain ⟨a,ia⟩ := (fn842.mpr cg.cut).val i.nat
    have ex : ∃ b : Money h.zf, IU842.G g i.val b.val :=
      ⟨⟨a,(apTyped cg.cut.1 ia).2⟩,ia⟩
    simp only [dite_eq_left ex]
    exact ex.choose_spec
  refine ⟨u,⟨g,fn842.mpr cg.cut,eg⟩,?_⟩
  intro i
  obtain ⟨x,ix⟩ := fp.val i.nat
  exact ⟨x,((ep _ _).mp ix).2,cg.matchAt ix (eg i)⟩

theorem Layers.eval (p : Layers h X L f n u) (l : d.law (allY X) L)
    (i : NatI h.zf) {t : M} (rt : read L (layer X f n.val i.val) t) : matchCut d t (u i).val := by
  obtain ⟨s,⟨a,ea,as'⟩,ms⟩ := p.value i
  obtain ⟨b,eb,bt⟩ := rt
  obtain rfl := h.zf.unique ea eb
  exact apUnique l.1 as' bt ▸ ms

theorem Layers.mass (p : Layers h X L f n u) (c : Coupled d (allY X) L m)
    (lm : IU842.law d.z d.w (allY X) m)
    (i : NatI h.zf) {a : M} (ea : spec a (layer X f n.val i.val)) :
    IU842.mass (zf842 h.zf) m a = u i := by
  obtain ⟨_,⟨b,eb,bs⟩,ms⟩ := p.value i
  have e := h.zf.unique eb ea
  subst b
  exact Mass.ext ((zf842 h.zf).valMass lm (c.forward h bs ms))

def approx (h : d.Inputs K) (n : NatI h.zf) (v : NatI h.zf → Money h.zf) :=
  (v (Dn h n)).divN (denomPos h n)

theorem lowerAt (p : Layers h X L f n u) (q : Sums h.zf u v)
    (mr : matchCut d r (approx h n v).val) : d.lower X L f n.val r := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨t,ft,et⟩ := q.tr
  let M' := Dn h n
  obtain ⟨a,fa,ea⟩ := z.assign M'.next.val (IU842.G t) (by fm) (IU842.cut d.z d.w)
    (fun i hi => ft.2 i (z.natSub M'.next.nat i hi)) (fun _ _ _ e => (ft.typed e).2)
  obtain ⟨s,cs⟩ := fromCuts h (IU842.named.ofSet M'.next.val) fa
  have atA (i : NatI h.zf) (le : i ≤ M') : ap a i.val (v i).val := by
    apply (ea _ _).mpr
    exact ⟨lt_of_le_of_lt le (NN.nextGt _),et i⟩
  have za := atA 0 (NN.nonneg _)
  rw [q.zero] at za
  obtain ⟨w,⟨_,mw⟩,_⟩ := cs.code.2 _ (NN.nextGt M')
  refine ⟨((matchIff h).mp mr).choose,_,_,s,w,digitAt h.zf h.unitCode.1.1 n,M'.step,
    cs.code,cs.backward h za (matchZero h),mw,?_,
    divShift h n _ (cs.matchAt mw (atA M' le_rfl)) mr⟩
  intro i im
  let j : NatI h.zf := ⟨i,natSub h.zf M'.nat _ im⟩
  have jl : j < M' := im
  obtain ⟨b,⟨_,jb⟩,_⟩ := cs.code.2 _ (lt_trans jl (NN.nextGt M'))
  obtain ⟨w,⟨_,jw⟩,_⟩ := cs.code.2 _ (lt_of_le_of_lt (NN.nextLe jl) (NN.nextGt M'))
  obtain ⟨x,rx,mx⟩ := p.value j
  refine ⟨_,b,w,x,j.step,jb,jw,rx,
    (matchPlus h (cs.matchAt jb (atA j jl.le)) mx
      (cs.matchAt jw (atA j.next (NN.nextLe jl)))).mpr ?_⟩
  rw [q.next]
  exact Mass.sum _ _
end
end IU841.Link
