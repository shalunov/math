import DyaFinite
import IU13BWordUpMaps

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)

theorem inclusion_adjoin (a x : M.obj) :
    e.j (M.adjoin a x) = E.adjoin (e.j a) (e.j x) := by
  apply E.laws.ext
  intro t
  rw [e.members,E.adjoin_iff,e.members]
  constructor
  · rintro ⟨y,h,rfl⟩
    rcases (M.adjoin_iff _ _ _).mp h with b|b
    · exact .inl ⟨y,b,rfl⟩
    · exact .inr (congrArg _ b)
  · rintro (⟨y,h,rfl⟩|h)
    · exact ⟨_,(M.adjoin_iff _ _ _).mpr (.inl h),rfl⟩
    · exact ⟨x,(M.adjoin_iff _ _ _).mpr (.inr rfl),h.symm⟩

theorem inclusion_finite_old {X : M.obj} {U : E.obj} (s : E.sub U (e.j X))
    (h : FiniteSet E U) : ∃ B, M.sub B X ∧ FiniteSet M B ∧ e.j B = U := by
  obtain ⟨K,k⟩ := family_exists M X
  have z : E.mem E.empty (e.j K) := by
    rw [←e.zero]
    exact (e.mem _ _).mpr ((k _).mpr ⟨fun _ t => (M.laws.empty_spec _ t).elim,empty_finite M⟩)
  have add (B x) (b : E.mem B (e.j K)) (t : E.mem x (e.j X)) :
      E.mem (E.adjoin B x) (e.j K) := by
    obtain ⟨D,r,rfl⟩ := (e.members _ _).mp b
    obtain ⟨u,v,rfl⟩ := (e.members _ _).mp t
    obtain ⟨sub,f⟩ := (k _).mp r
    rw [← inclusion_adjoin e]
    apply (e.mem _ _).mpr
    exact (k _).mpr ⟨fun y hy => ((M.adjoin_iff _ _ _).mp hy).elim (sub y)
      (fun b => b.symm ▸ v),finite_add f⟩
  obtain ⟨B,u,rfl⟩ := (e.members _ _).mp (closed_finite z add s h)
  exact ⟨B,((k _).mp u).1,((k _).mp u).2,rfl⟩

theorem inclusion_product {A B P : M.obj} (p : M.Product A B P) :
    E.Product (e.j A) (e.j B) (e.j P) := by
  intro z
  rw [e.members]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := (p _).mp ht
    exact ⟨_,_,(e.mem _ _).mpr ha,(e.mem _ _).mpr hb,e.ordered _ _⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (e.members _ _).mp ha
    obtain ⟨v,hv,rfl⟩ := (e.members _ _).mp hb
    exact ⟨_,(p _).mpr ⟨u,v,hu,hv,rfl⟩,e.ordered _ _⟩

theorem inclusion_map_back {A B f : M.obj} (h : E.Map (e.j f) (e.j A) (e.j B)) :
    M.Map f A B := by
  have rel : M.Rel A B f (M.atPair f) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z hz
    obtain ⟨a,am,ae⟩ := h.1 _ ((e.mem _ _).mpr hz)
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp am
    obtain ⟨j,hj,explicit⟩ := (e.members _ _).mp (h.2 _ ((e.mem _ _).mpr hi)).1
    exact ⟨i,j,hi,hj,e.inj _ _ (ae.trans ((congrArg (E.ordered (e.j i)) explicit.symm).trans (e.ordered _ _).symm))⟩
  apply (rel.map ?_).1
  intro i hi
  obtain ⟨hm,ha⟩ := h.2 _ ((e.mem _ _).mpr hi)
  obtain ⟨j,hj,ej⟩ := (e.members _ _).mp hm
  have edge : M.atPair f i j := (e.graph _ _ _).mp (ej.symm ▸ ha)
  exact ⟨j,hj,edge,fun k _ hk => e.inj _ _ ((map_at h ((e.graph _ _ _).mpr hk)).symm.trans
    (map_at h ((e.graph _ _ _).mpr edge)))⟩

theorem finite_map_graph (N : ZFCModel.{0}) {n κ g : N.obj}
    (nw : N.mem n N.omega) (gm : N.Map g n κ) : FiniteSet N g := by
  obtain ⟨R,rr⟩ := N.relate g n (N.env κ)
    (fun e => ∃ u, N.mem u (e 2) ∧ e 0 = N.ordered (e 1) u) (by sets16410)
  have rel : N.Rel g n R (fun p i => ∃ u, N.mem u κ ∧ p = N.ordered i u) := rr
  apply finite_of_le _ nw
  apply disjoint_codes rel
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := gm.1 _ hp
    exact ⟨i,hi,_,(gm.2 _ hi).1,rfl⟩
  · rintro p q i hp hq hi ⟨u,_,rfl⟩ ⟨v,_,rfl⟩
    rw [←map_at gm hp,←map_at gm hq]

theorem inclusion_finite_map_old {n κ : M.obj} {g : E.obj}
    (nw : M.mem n M.omega) (gm : E.Map g (e.j n) (e.j κ)) :
    ∃ f, M.Map f n κ ∧ e.j f = g := by
  obtain ⟨A,a⟩ := M.cartesian n κ
  have b := inclusion_product e a
  have sub : E.sub g (e.j A) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := gm.1 _ hp
    exact (b _).mpr ⟨i,E.app g i,hi,(gm.2 _ hi).1,rfl⟩
  have nw' : E.mem (e.j n) E.omega := e.natural ▸ (e.mem _ _).mpr nw
  obtain ⟨f,_,_,rfl⟩ := inclusion_finite_old e sub (finite_map_graph E nw' gm)
  exact ⟨f,inclusion_map_back e gm,rfl⟩

end IU13B1.NativeProjection
