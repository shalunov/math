import IU13B1SubsetNames
import IU13B1OmegaTwo

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G) {k : M.obj}

theorem power_bound (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    {a I : M.obj} (prod : M.Product a A.carrier I) :
    (extension A g).AtMost ((extension A g).power (e.j a)) (e.j (M.power I)) := by
  let E := extension A g
  let H := filterObj A g
  obtain ⟨R,r⟩ := E.relate (E.power (e.j a)) (e.j (M.power I)) (push (e.j a) (E.env H))
    (fun s => ∀ x, E.mem x (s 0) ↔ E.mem x (s 2) ∧
      ∃ p, E.mem p (s 3) ∧ E.atPair (s 1) x p) (by int16410)
  change E.Rel (E.power (e.j a)) (e.j (M.power I)) R
    (fun Y N => ∀ x, E.mem x Y ↔ E.mem x (e.j a) ∧ ∃ p, E.mem p H ∧ E.atPair N x p) at r
  apply disjoint_codes r
  · intro Y hy
    obtain ⟨N,hN,t⟩ := subset_name A g e same prod Y
    refine ⟨_,(e.mem _ _).mpr hN,?_⟩
    intro x
    constructor
    · intro q
      have xa := (E.laws.power_spec _ _).mp hy _ q
      refine ⟨xa,?_⟩
      obtain ⟨u,hu,rfl⟩ := (e.members _ _).mp xa
      obtain ⟨p,hp,w⟩ := (t u hu).mp q
      have j : E.mem (e.j p) H := by rw [same]; exact (in_filter A g p).mpr hp
      exact ⟨_,j,(e.graph _ _ _).mpr w⟩
    · rintro ⟨xa,p,hp,q⟩
      obtain ⟨u,hu,rfl⟩ := (e.members _ _).mp xa
      obtain ⟨v,hv,rfl⟩ := (filter_mem A g _).mp hp
      rw [← same v] at q
      exact (t u hu).mpr ⟨v,hv,(e.graph _ _ _).mp q⟩
  · exact fun _ _ _ _ _ _ h l => E.laws.ext _ _ fun x => (h x).trans (l x).symm

theorem inaccessible_upward (h : Inaccessible M k) (small : Small M k A.carrier) :
    Inaccessible (extension A g) (check A g k) := by
  let e : Inclusion M (extension A g) :=
    ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
  have ew : (extension A g).mem (extension A g).omega (e.j k) := by
    rw [← e.natural]
    exact (e.mem _ _).mpr h.2.1
  obtain ⟨c,r⟩ := regular_from_bounds (ord_image e h.1.1)
    (bounded_upward A g e (fun _ => rfl) h small)
  refine ⟨c,ew,r,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hx
  obtain ⟨I,t⟩ := M.cartesian a A.carrier
  obtain ⟨d,v,s⟩ := h.powers (small_product h.1.1 h.2.1 ⟨a,ha,M.refl_bound _⟩ small t)
  exact ⟨e.j d,(e.mem _ _).mpr v,trans (power_bound A g e (fun _ => rfl) t)
    (Names.checked_size e s)⟩

end IU13B1.Large
