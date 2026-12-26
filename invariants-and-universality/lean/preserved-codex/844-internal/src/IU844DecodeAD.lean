import IU844Segments
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000

namespace Bridge
variable (Lk : Bridge z w)
include Lk

theorem strategy (l : M) (ms : Maps s X w) (hx : Histories w X) (D : M) :
    ∃ t, IU842.fn t (IU842.stage z w l) (IU842.N w) ∧
    ∀ a b p h v, IU842.op a b p → IU842.stage z w l p → h ∈ᵐ X →
      ((l = z ∧ Weave D a b h) ∨ (¬ l = z ∧ Weave D b a h)) →
      App s h v → IU842.G t p v := by
  let R := fun p v => ∃ a b h, Ordered a b p ∧ h ∈ᵐ X ∧
    ((l = z ∧ Weave D a b h) ∨ (¬ l = z ∧ Weave D b a h)) ∧ App s h v
  have dr : Internal₂ R := by
    intro α p v hp hv
    unfold R
    repeat' first | apply FO.weave | in_step
  have un : ∀ p v u, R p v → R p u → v = u := by
    rintro p v u ⟨a,b,h,o,hx',r,hv⟩ ⟨a',b',h',o',hh',r',hu⟩
    obtain ⟨rfl,rfl⟩ := o.inj o'
    obtain ⟨_,_,mh⟩ := (hx _).1 hx'
    obtain ⟨_,_,mh'⟩ := (hx _).1 hh'
    have eq : h = h' := by
      rcases r with ⟨e,p⟩|⟨e,p⟩
      · exact p.same (r'.resolve_right (fun b => b.1 e)).2 mh.1 mh'.1 Lk.zf
      · exact p.same (r'.resolve_left (fun b => e b.1)).2 mh.1 mh'.1 Lk.zf
    subst h'
    exact ms.1.unique hv hu
  let P := fun p v => R p v ∨ (¬(∃ u, R p u) ∧ v = z)
  have dp : Internal₂ P := by
    intro α p v hp hv
    unfold P
    repeat' first | apply dr | in_step
  obtain ⟨H,hh⟩ := Lk.donor.stageSet l
  have tt : ∀ p, p ∈ᵐ H → ∃! v, P p v := by
    intro p _
    by_cases hit : ∃ u, R p u
    · obtain ⟨u,h⟩ := hit
      exact ⟨u,.inl h,fun v hv => un p v u (hv.resolve_right (fun b => b.1 ⟨u,h⟩)) h⟩
    · exact ⟨z,.inr ⟨hit,rfl⟩,fun v hv => (hv.resolve_left (fun r => hit ⟨v,r⟩)).2⟩
  obtain ⟨t,gt,rep⟩ := Lk.zf.graphOf _ H dp tt
  have mt : Maps t H w := by
    refine ⟨gt,?_⟩
    intro p v _ h
    rcases ((rep p v).1 h).2 with ⟨_,_,h,_,hh',_,hv⟩|⟨_,rfl⟩
    · exact ms.2 h v hh' hv
    · exact Lk.zf.zmem Lk.hw Lk.ez
  exact ⟨t,mt.fn hh (fun _ => Iff.rfl),fun a b p h v o st hh' link r =>
    (rep p v).2 ⟨(hh p).2 st,.inl ⟨a,b,h,o,hh',link,r⟩⟩⟩

theorem payoff (D A : M) : ∃ B, (∀ p, p ∈ᵐ B → Maps p w w) ∧
    ∀ x y p, Maps x w w → Maps y w w → Maps p w w → Weave D x y p →
      DoubleRun w D → (p ∈ᵐ B ↔ App A x y) := by
  obtain ⟨P,hP⟩ := Lk.zf.mapsSpace w w
  obtain ⟨B,hB⟩ := Lk.zf.sep
    (fun p => ∃ x y, x ∈ᵐ P ∧ y ∈ᵐ P ∧ Weave D x y p ∧ App A x y) P
    (by repeat' first | apply FO.weave | in_step)
  refine ⟨B,fun p h => (hP p).1 ((hB p).1 h).1,?_⟩
  intro x y p mx my mp wp hd
  refine ⟨fun h => ?_,fun h => (hB p).2 ⟨(hP p).2 mp,x,y,(hP x).2 mx,(hP y).2 my,wp,h⟩⟩
  obtain ⟨_,u,v,up,vp,q,r⟩ := (hB p).1 h
  obtain ⟨rfl,rfl⟩ := wp.samePair q mx my ((hP _).1 up) ((hP _).1 vp) mp.1 Lk.zf Lk.hw hd
  exact r

end Bridge

end IU844
