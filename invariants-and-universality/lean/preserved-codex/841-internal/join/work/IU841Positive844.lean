import IU841Raw844
import IU844PosPart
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
open IU844 (Maps App Graph)
variable {i j k b Z D : M}


theorem represented844 (h : d.Inputs K) (rep : IU844.Represented d.w d.C d.Y d.q m) :
    cutRep d m := by
  have z := bridge844 h.zf
  obtain ⟨⟨A,pa,fa⟩,ρ,⟨B,bor,fb⟩,read⟩ := rep
  have lm := (z.law (P := allY d.Y) fa.1 pa).mp fa
  refine ⟨lm,ρ,(z.law (P := d.bor) bor.1 (borelDom844 h bor)).mp fb,?_⟩
  intro a v av
  obtain ⟨U,x,pre,ax,D,V,du,uv,dx,vx⟩ := read a (lm.1.typed av).1
  obtain rfl := fa.2.1.unique ax av
  refine ⟨D,V,dx,vx,?_,?_⟩
  · intro i id'
    obtain ⟨y,ya,iy⟩ := (pre _).mp (du _ id')
    exact ⟨y,iy,ya⟩
  · exact fun _ y iy ya => uv _ ((pre _).mpr ⟨y,ya,iy⟩)

theorem positivePart (h : d.Inputs K) (hl : d.fair L) : PositivePart d L := by
  intro τ pt no
  obtain ⟨m,coin⟩ := coinTrace h hl
  obtain ⟨t,ct⟩ := toCuts h (allNamed h.zf d.Y) pt.1.1
  have z := bridge844 h.zf
  obtain ⟨lt,x,ox,yx⟩ := (ct.prob h ((zf842 h.zf).fullField d.Y)).mp pt
  have full : IU844.FullProbability d.w d.Y t :=
    ⟨z.fullLaw lt,x,yx,(z.unit (z.real.mpr ox.1)).mpr ox⟩
  obtain ⟨s,rep,⟨v,yv,nz⟩,dom⟩ :=
    IU844.printed_internal_positive_part_8_4_4 M z.zf d.w z.hw (ad844 h) d.C (cantor844 h)
      m (fair844 coin) d.Y d.q (quotient844 h) t full (rawZero844 coin ct no)
  have rs := represented844 h rep
  obtain ⟨σ,cs⟩ := fromCuts h (allNamed h.zf d.Y) rs.1.1
  refine ⟨σ,(cs.rep h).mpr rs,(cs.order h ct).mpr
    (fun _ _ _ ax ay => dom _ _ _ (rs.1.1.typed ax).1 ax ay),?_⟩
  obtain ⟨u,⟨_,yu⟩,_⟩ := cs.code.2 _ (subRefl d.Y)
  refine ⟨u,yu,?_⟩
  rintro rfl
  exact z.nonempty.mp nz (apUnique cs.cut yv (cs.forward h yu (matchZero h)))

theorem protectedInputs (h : d.Inputs K) (hl : d.fair L) : d.Protected L :=
  ⟨comparison h,positivePart h hl⟩
end
end IU841.Link
