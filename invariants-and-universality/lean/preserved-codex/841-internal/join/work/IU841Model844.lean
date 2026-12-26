import IU841SquareExchange
import IU844Turns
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

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}

scoped instance as844 : IU844.L.Structure M := symbol.reduct M

open IU844 (Maps App Graph)
variable {i j k b Z D : M}

theorem definable844 {α : Type} {p : Set (α → M)}
    (hp : (Set.univ : Set M).Definable IU844.L p) :
    (Set.univ : Set M).Definable Language.graph p := by
  obtain ⟨φ,hφ⟩ := Set.definable_iff_exists_formula_sum.mp hp
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨symbol.onFormula φ,?_⟩
  rw [hφ]
  let ψ : IU842.L.Formula (↥(Set.univ : Set M) ⊕ α) := φ
  apply Set.ext
  intro v
  change ψ.Realize (Sum.elim Subtype.val v) ↔ (symbol.onFormula ψ).Realize (Sum.elim Subtype.val v)
  simp only [symbol.realize_onFormula]

theorem omega844 (z : d.ZF) : IU844.Omega d.w := by
  have empty : IU844.EmptySet d.z := (zf842 z).empty
  refine ⟨⟨⟨d.z,empty,z.inductiveNat.1⟩,z.inductiveNat.2⟩,?_⟩
  rintro a ⟨⟨x,ex,xa⟩,st⟩
  obtain rfl := z.ext x d.z (fun y => iff_of_false (ex y) (empty y))
  exact z.leastNat _ ⟨xa,st⟩

theorem zf844 (z : d.ZF) : IU844.ZF M :=
  ⟨z.ext,⟨d.z,(zf842 z).empty⟩,z.pairing,z.union,z.power,⟨d.w,(omega844 z).1⟩,
    z.foundation,fun P hp => z.separation P (definable844 hp),
    fun P hp => z.replacement P (definable844 hp)⟩

theorem maps844 {f X Y : M} : Maps f X Y ↔ fn (el X) (el Y) f := by
  constructor
  · rintro ⟨⟨g,hg⟩,ty⟩
    refine ⟨?_,fun i ix => ?_⟩
    · intro p pf
      obtain ⟨x,y,xx,op⟩ := g _ pf
      exact ⟨x,y,xx,ty _ _ xx ⟨p,pf,op⟩,op⟩
    · obtain ⟨y,iy,uniq⟩ := hg _ ix
      exact ⟨y,⟨ty _ _ ix iy,iy⟩,fun _ z => uniq _ z.2⟩
  · intro ff
    refine ⟨⟨?_,?_⟩,fun _ _ _ xy => (apTyped ff.1 xy).2⟩
    · intro p pf
      obtain ⟨x,y,xx,_,op⟩ := ff.1 _ pf
      exact ⟨x,y,xx,op⟩
    · intro i ix
      obtain ⟨y,⟨_,iy⟩,_⟩ := ff.2 _ ix
      exact ⟨y,iy,fun _ jy => apUnique ff jy iy⟩

theorem cantor844 (h : d.Inputs K) : IU844.Cantor d.w d.C :=
  ⟨d.b,⟨d.z,d.o,(zf842 h.zf).empty,h.zf.one,h.zf.two⟩,
    fun x => (h.cantor x).trans maps844.symm⟩

theorem quotient844 (h : d.Inputs K) : IU844.CountableQuotient d.w d.C d.Y d.q := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  refine ⟨⟨maps844.mpr h.quotientMap,?_⟩,?_⟩
  · intro y yy
    obtain ⟨x,xy⟩ := (h.fibers y yy).1
    exact ⟨x,(apTyped h.quotientMap.1 xy).1,xy⟩
  intro y yy
  obtain ⟨⟨u,uy⟩,a,fa,inj⟩ := h.fibers y yy
  let Q (i x : M) := IU842.G a x i ∨ (x = u ∧ ¬ ∃ t, IU842.G a t i)
  obtain ⟨g,fg,eg⟩ := z.assign d.w Q (by fm) (el d.C) (by
    intro i _
    by_cases e : ∃ t, IU842.G a t i
    · obtain ⟨t,ti⟩ := e
      exact ⟨t,.inl ti,fun _ k => k.elim (fun si => inj _ _ _ si ti)
        (fun v => (v.2 ⟨t,ti⟩).elim)⟩
    · exact ⟨u,.inr ⟨rfl,e⟩,fun _ k => k.elim (fun si => (e ⟨_,si⟩).elim) And.left⟩)
    (fun _ _ _ k => (apTyped h.quotientMap.1
      (show ap d.q _ y from k.elim (fun xi => (apTyped fa.1 xi).1)
        (fun ⟨e,_⟩ => e.symm ▸ uy))).1)
  refine ⟨g,maps844.mpr (fn842.mp fg),?_⟩
  intro x _
  constructor
  · intro xy
    obtain ⟨i,⟨ni,xi⟩,_⟩ := fa.2 _ xy
    exact ⟨i,ni,(eg _ _).mpr ⟨ni,.inl xi⟩⟩
  · rintro ⟨i,_,ix⟩
    exact ((eg _ _).mp ix).2.elim (fun xi => (apTyped fa.1 xi).1)
      (fun ⟨e,_⟩ => e.symm ▸ uy)
end
end IU841.Link
