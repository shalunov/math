import IU841Projection
import IU841Choice
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {P f g m r L : M}
open IU842 (allY)

variable {p : M}
open Data (rect)

theorem continuous (h : d.Inputs K) {F : NatI h.zf → NatI h.zf} (coord : Coordinate h.zf p F)
    {x y u : M} (xy : ap p x y) (wu : d.word u) (uy : sub u y) :
    ∃ s, d.word s ∧ sub s x ∧ ∀ a b, sub s a → ap p a b → sub u b := by
  obtain ⟨n,nn,fu⟩ := wu
  obtain ⟨xc,yc⟩ := apTyped coord.fn'.1 xy
  let N : NatI h.zf := ⟨n,nn⟩
  obtain ⟨s,fs,sx⟩ := wordPrefix h xc (N+N).nat
  refine ⟨s,⟨_,(N+N).nat,fs⟩,sx,?_⟩
  intro a b sa ab
  obtain ⟨ac,bc⟩ := apTyped coord.fn'.1 ab
  have ax := (prefixAgrees h xc fs sx ac).mp sa
  apply (prefixAgrees h yc fu uy bc).mpr
  unfold IU822Internal.DiagProb.agrees at ax ⊢
  simp only [memDef,app822] at ax ⊢
  intro i hi
  let I : NatI h.zf := ⟨i,natSub h.zf nn i hi⟩
  exact sameBit h bc yc I.nat ((coord.read _ _ ab I).trans
    ((ax _ (coord.small I N hi) d.o).trans (coord.read _ _ xy I).symm))

theorem wordSet (h : d.ZF) : IU842.named d.word := by
  obtain ⟨H,e⟩ := (zf842 h).historySet
  have hd : (Set.univ : Set M).Definable₁ Language.graph {s | d.word s} :=
    Form.wordDef d (Form.varAt (0 : Fin 1))
  obtain ⟨W,ew⟩ := h.separation _ hd H
  exact ⟨W,fun i => (ew i).trans ⟨And.right,fun t => ⟨(e _).mpr (wordHist h t),t⟩⟩⟩

theorem relationSet (h : d.ZF) : IU842.named (rel d.word d.word) := by
  obtain ⟨W,ew⟩ := wordSet h
  obtain ⟨B,eb⟩ := (zf842 h).product W W
  obtain ⟨R,er⟩ := h.power B
  refine ⟨R,fun i => (er i).trans ?_⟩
  constructor
  · intro u t ti
    obtain ⟨x,y,xw,yw,xy⟩ := (eb t).mp (u t ti)
    exact ⟨x,y,(ew x).mp xw,(ew y).mp yw,xy⟩
  · intro u t ti
    obtain ⟨x,y,xw,yw,xy⟩ := u _ ti
    exact (eb t).mpr ⟨x,y,(ew x).mpr xw,(ew y).mpr yw,xy⟩

def preCode (p a s t : M) :=
  ∃ u, IU842.G a u t ∧ ∀ x y, IU842.sub s x → IU842.G p x y → IU842.sub u y

theorem inverseCodes (h : d.ZF) (p : M) :
    ∃ W, fn (rel d.word d.word) (rel d.word d.word) W ∧
      ∀ a b, ap W a b → ∀ s t, ap b s t ↔ d.word s ∧ d.word t ∧ preCode p a s t := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨T,eT⟩ := wordSet h
  have z := zf842 h
  let R (a b : M) := IU842.rel b (IU842.members T) (IU842.members T) ∧
    ∀ s t, IU842.G b s t ↔ IU842.e s T ∧ IU842.e t T ∧ preCode p a s t
  obtain ⟨W,fW,eW⟩ := z.assignOn (relationSet h) R (by fm) (rel d.word d.word) (by
    intro a _
    obtain ⟨b,fb,eb⟩ := z.relSet T T (preCode p a) (by fm)
    refine ⟨b,⟨fb,eb⟩,?_⟩
    rintro u ⟨fu,eu⟩
    exact graphExt h fu fb (fun _ _ => (eu _ _).trans (eb _ _).symm)) (by
      intro a b _ r t tb
      obtain ⟨x,y,xt,yt,xy⟩ := r.1 _ tb
      exact ⟨x,y,(eT _).mp xt,(eT _).mp yt,xy⟩)
  exact ⟨W,fn842.mp fW,fun _ _ ab s t =>
    (((eW _ _).mp ab).2.2 s t).trans (and_congr (eT s) (and_congr (eT t) Iff.rfl))⟩

theorem coordinate (h : d.Inputs K) (hl : d.fair L) (p r : M) (eo : d.evenOdd p r)
    (g : M) (sel : g = p ∨ g = r) : ∃ W, d.openMap L g W := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨F,coord⟩ := coordinateIndex h.zf eo g sel
  obtain ⟨W,fw,ew⟩ := inverseCodes h.zf g
  refine ⟨W,fw,?_⟩
  intro a b ab
  have e (x s y : M) (xs : ap g x s) : rect b x y ↔ rect a s y := by
    constructor
    · rintro ⟨u,t,ut,ux,ty⟩
      obtain ⟨_,_,v,vt,w⟩ := (ew a b ab u t).mp ut
      exact ⟨v,t,vt,w _ _ ux xs,ty⟩
    · rintro ⟨v,t,vt,vs,ty⟩
      obtain ⟨wv,wt⟩ := apTyped (apTyped fw.1 ab).1 vt
      obtain ⟨u,wu,ux,prop⟩ := continuous h coord xs wv vs
      exact ⟨u,t,(ew a b ab u t).mpr ⟨wu,wt,v,vt,prop⟩,ux,ty⟩
  refine ⟨fun x s y xs _ => e x s y xs,?_⟩
  rintro y v _ ⟨A,hA,av⟩
  obtain ⟨U,iv⟩ := (zf842 h.zf).inverseExists (fn842.mpr coord.fn') A
  refine ⟨U,?_,projectMass h hl coord (fun _ t => ((hA _).mp t).1) iv v av⟩
  intro x
  constructor
  · intro xu
    obtain ⟨s,xs,sa⟩ := (iv _).mp xu
    exact ⟨(apTyped coord.fn'.1 xs).1,(e _ _ y xs).mpr ((hA _).mp sa).2⟩
  · rintro ⟨xc,bx⟩
    obtain ⟨s,⟨sc,xs⟩,_⟩ := coord.fn'.2 _ xc
    exact (iv _).mpr ⟨s,xs,(hA _).mpr ⟨sc,(e _ _ y xs).mp bx⟩⟩
end
end IU841.Link
