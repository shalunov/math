import RR.ModelGridPlane
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

theorem project_uniform (u : Inside f) (v : Inside g)
    (w : Plane d n f) (c : Plane (plus d a) (plus n b) g) :
    Uniform (project f g d n) (pow (plus d n)) (pow (plus (plus d a) (plus n b))) (plus a b) := by
  refine ⟨project_in u v _ _,fun i _ => (project_spec w g i).1,fun i l => ?_⟩
  obtain ⟨x,y,e,p,q⟩ := w.has l
  let P := inflate (fun z => z = x) d a
  let Q := inflate (fun z => z = y) n b
  have t : Card (rectangle P Q) (pow (plus a b)) := product_card
    (inflateD (fun i => i.eq (Num.const _)) n b)
    (inflate_card (fun i => i.eq (Num.const _)) (Card.one (fun _ => Iff.rfl))
      (fun _ z => z.symm ▸ p) a)
    (inflate_card (fun i => i.eq (Num.const _)) (Card.one (fun _ => Iff.rfl))
      (fun _ z => z.symm ▸ q) b)
  let m := pow (plus (plus d a) (plus n b))
  have z (j) (h : rectangle P Q j) : Copies (Level (plus d a)) (plus n b) j := by
    obtain ⟨s,t,rfl,k,r⟩ := h
    exact ⟨_,_,rfl,k.1,r.1⟩
  apply t.map (index_in v m)
  · intro r s k h a
    exact (c.recovers (z _ k)).2.symm.trans ((congrArg g a).trans (c.recovers (z _ h)).2)
  intro j
  constructor
  · rintro ⟨y,p₀⟩
    have l₀ := (project_spec w g j).2
    rw [p₀,e] at l₀
    obtain ⟨r,s,o,t,u⟩ := c.has y
    simp only [o,lo_cp,hi_cp] at l₀
    obtain ⟨v,w⟩ := cp_inj l₀
    have r₀ := c.recovers (c.has y)
    exact ⟨g j,⟨_,_,o,⟨t,v.symm⟩,u,w.symm⟩,c.1 _ _ r₀.1 y r₀.2⟩
  rintro ⟨r,h,rfl⟩
  obtain ⟨d₀,t₀⟩ := c.recovers (z _ h)
  obtain ⟨r,s,rfl,j,t⟩ := h
  have v₀ := project_spec w g (index g m (cp r s))
  refine ⟨d₀,w.1 _ _ v₀.1 l ?_⟩
  rw [v₀.2,e]
  change g (index g m (cp r s)) = _ at t₀
  simp only [t₀,lo_cp,hi_cp,j.2,t.2]

end RR.Internal.Cubical
