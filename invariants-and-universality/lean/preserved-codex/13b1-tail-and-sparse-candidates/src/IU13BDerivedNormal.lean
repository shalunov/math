import IU13BDerivedComplete

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

def Normal (M : ZFCModel.{0}) (κ U : M.obj) :=
  ∀ A f, M.mem A U → M.Map f A κ → (∀ x, M.mem x A → M.mem (M.app f x) x) →
    ∃ i B, M.mem i κ ∧ M.mem B U ∧ M.sub B A ∧ ∀ x, M.mem x B → M.app f x = i

variable (h : Domain M X N j κ)
include h

theorem normal (k : Fiber M κ j κ U) : Normal M κ U := by
  intro A f i m reg
  obtain ⟨s,l⟩ := (k _).mp i
  have ax := h.sets A s
  have kn := h.target _ (h.elem.1.2 _ ax).1 _ l
  have mf : M.mem f X := by
    apply h.maps
    intro t u
    obtain ⟨x,b,rfl⟩ := m.1 _ u
    exact ⟨_,_,s _ b,h.ord.1 _ (m.2 _ b).1,rfl⟩
  have r := h.elem.transfer3 ((((Emb.member M 4 0).imp
    (((Emb.member M 5 4).and (Emb.dLink M)).some 5)).all 4).all 3) ax ax mf
  have q : ∃ y, M.mem y N ∧ M.mem y κ ∧ Emb.Link M N (M.app j f) κ y := by
    refine r.mp ?_ κ kn κ kn l
    intro _ _ x hx xa
    have y := h.source _ hx _ (reg x xa)
    exact ⟨_,y,reg x xa,(Emb.link_iff h.source mf hx y).mpr (m.2 _ xa).2⟩
  obtain ⟨y,yn,yk,edge⟩ := q
  obtain ⟨B,b⟩ := M.cut A (push f (M.env y)) (fun s => M.atPair (s 1) (s 0) (s 2)) (by int16410)
  change ∀ x, M.mem x B ↔ M.mem x A ∧ M.atPair f x y at b
  have sb : M.sub B A := fun _ u => ((b _).mp u).1
  have z : M.sub B κ := fun _ t => s _ (sb _ t)
  have w := h.elem.transfer3 ((((((Emb.equal M 5 1).and (Emb.dLink M)).imp
    (Emb.member M 4 0)).all 5).all 4).all 3) (h.sets _ z) (h.source _ h.point _ yk) mf
  have port : M.mem κ (M.app j B) := by
    refine w.mp ?_ κ kn κ kn y yn ⟨(h.fixed _ yk).symm,edge⟩
    rintro _ _ x hx y₀ hy ⟨p,a⟩
    change y₀ = y at p
    subst y₀
    have u := (Emb.link_iff h.source mf hx hy).mp a
    exact (b _).mpr ⟨(pair_domain m u).1,u⟩
  exact ⟨y,B,yk,(k _).mpr ⟨z,port⟩,sb,fun _ u => map_at m ((b _).mp u).2⟩

end IU13B1.Derived
