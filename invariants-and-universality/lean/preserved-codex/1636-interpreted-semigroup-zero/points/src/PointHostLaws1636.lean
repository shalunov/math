import PointHost1636

/-! The recoding respects the complete nominal law on every smaller
Boolean piece, even when the chosen support is only local. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {p : A} {M : Hosts.Semi A} {X G J : Name A}
    {x y : Hosts.Point A}

namespace CodedSemi

theorem product (m : CodedSemi M p X G J) (hx : U.holds (M.carrier x))
    (hy : U.holds (M.carrier y)) {a b : Obj U}
    (ea : Edge (obj U J) a (pt U x)) (eb : Edge (obj U J) b (pt U y)) :
    ∃ c, App (obj U G) a b c ∧ Edge (obj U J) c (pt U (M.mul x y)) := by
  have j := (m.legal U (((m.carrier U _).mp hx).1)).2.2
  obtain ⟨u,v,c,eu,ev,r,e⟩ := m.mul U x y hx hy
  rw [j.2 _ (j.1.bounds ea).1 _ (j.1.bounds eu).1 _ ea eu,
    j.2 _ (j.1.bounds eb).1 _ (j.1.bounds ev).1 _ eb ev]
  exact ⟨c,r,e⟩

theorem closed (m : CodedSemi M p X G J) (hx : U.holds (M.carrier x))
    (hy : U.holds (M.carrier y)) : U.holds (M.carrier (M.mul x y)) := by
  obtain ⟨_,_,c,_,_,_,e⟩ := m.mul U x y hx hy
  have hv := ((m.carrier U _).mp hx).1
  exact (m.carrier U _).mpr ⟨hv,c,((m.legal U hv).2.2.1.bounds e).1,e⟩

theorem congruent (m : CodedSemi M p X G J) (hx : U.holds (M.carrier x))
    {z : Hosts.Point A} (e : pt U x = pt U z) : U.holds (M.carrier z) := by
  apply (m.carrier U z).mpr
  rw [← e];exact (m.carrier U x).mp hx

theorem laws (m : CodedSemi M p X G J) (r : A) : M.Laws r := by
  constructor
  · intro q _ a b ha eq
    exact detected fun V hv => m.congruent (V.up ha hv) ((pt_eq ..).mpr (V.up eq hv))
  · intro q _ a b ha hb
    exact detected fun V hv => m.closed (V.up ha hv) (V.up hb hv)
  · intro q _ a b c d ha hb e f
    refine detected fun V hv => (pt_eq ..).mp ?_
    have u := V.up ha hv
    have v := V.up hb hv
    obtain ⟨h,i,_,ei⟩ := (m.carrier V a).mp u
    obtain ⟨_,j,_,ej⟩ := (m.carrier V b).mp v
    have eq := (pt_eq ..).mpr (V.up e hv)
    have fq := (pt_eq ..).mpr (V.up f hv)
    obtain ⟨w,ew,k⟩ := m.product u v ei ej
    rw [eq] at ei
    rw [fq] at ej
    obtain ⟨t,et,s⟩ := m.product (m.congruent u eq) (m.congruent v fq) ei ej
    rw [Arr.unique (m.legal V h).1 ew et] at k
    exact (m.legal V h).2.2.1.unique k s
  · intro q _ a b c ha hb hc
    refine detected fun V hv => (pt_eq ..).mp ?_
    have u := V.up ha hv
    have v := V.up hb hv
    have w := V.up hc hv
    obtain ⟨h,i,_,ei⟩ := (m.carrier V a).mp u
    obtain ⟨_,j,_,ej⟩ := (m.carrier V b).mp v
    obtain ⟨_,k,_,ek⟩ := (m.carrier V c).mp w
    obtain ⟨t,et,ft⟩ := m.product u v ei ej
    obtain ⟨l,el,fl⟩ := m.product v w ej ek
    obtain ⟨d,ed,fd⟩ := m.product (m.closed u v) w ft ek
    obtain ⟨z,ez,fz⟩ := m.product u (m.closed v w) ei fl
    obtain ⟨f,g,a'⟩ := m.legal V h
    rw [semigroup_assoc f g et el ed ez] at fd
    exact a'.1.unique fd fz
end CodedSemi
end IU.Model1636.Extension
