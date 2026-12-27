import TripleGraph16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Vec
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {θ : M.obj} {E : Axes P θ}
namespace Realizes
variable (J : Realizes E)

theorem finite_axes {F} (_sub : M.sub F J.G.carrier) (fin : FiniteSet M F) :
    ∃ U V, Closed P θ U ∧ Closed P (space P θ) V ∧ FiniteSet M U ∧ FiniteSet M V ∧
      ∀ a : Triple E, M.mem a.code F → M.mem a.x.code U ∧ M.mem a.y.code V := by
  obtain ⟨n,m,q⟩ := fin
  obtain ⟨L,l⟩ := M.defineSet E.L.carrier (fun x => ∃ y z, M.mem z F ∧ z=M.ordered x y)
    (by ev16410)
  obtain ⟨R,r⟩ := M.defineSet E.R.carrier (fun y =>
    ∃ x z t v, M.mem v F ∧ v=M.ordered x t ∧ t=M.ordered y z) (by ev16410)
  have low : M.AtMost L F := by
    obtain ⟨g,b⟩ := M.defineRel L F (fun x z => ∃ y, z=M.ordered x y) (by ev16410)
    apply disjoint_codes b
    · intro x u
      obtain ⟨_,y,z,e,p⟩ := (l _).mp u
      exact ⟨z,e,y,p⟩
    · rintro x y _ _ _ _ ⟨a,rfl⟩ ⟨b,p⟩
      exact (ordered_inj (M := M) p).1
  have high : M.AtMost R F := by
    obtain ⟨g,b⟩ := M.defineRel R F (fun y v => ∃ x z t, v=M.ordered x t ∧ t=M.ordered y z)
      (by ev16410)
    apply disjoint_codes b
    · intro y u
      obtain ⟨_,x,z,t,v,e,p,d⟩ := (r _).mp u
      exact ⟨v,e,x,z,t,p,d⟩
    · rintro x y _ _ _ _ ⟨a,z,t,rfl,rfl⟩ ⟨b,u,v,p,rfl⟩
      exact (ordered_inj (M := M) (ordered_inj (M := M) p).2).1
  obtain ⟨U,_,c,f,h⟩ := finite_span (A := θ) (P := P) (F := L)
    (fun _ u => E.L.within _ ((l _).mp u).1)
    (finite_of_le (ZFCModel.trans low (small_of_equinum q)) m)
  obtain ⟨V,_,d,g,k⟩ := finite_span (A := space P θ) (P := P) (F := R)
    (fun _ u => E.R.within _ ((r _).mp u).1)
    (finite_of_le (ZFCModel.trans high (small_of_equinum q)) m)
  exact ⟨U,V,c,d,f,g,fun a u =>
    ⟨h _ ((l _).mpr ⟨a.hx,_,_,u,rfl⟩),k _ ((r _).mpr ⟨a.hy,_,_,_,_,u,rfl,rfl⟩)⟩⟩

theorem local_finite (F) (sub : M.sub F J.G.carrier) (fin : FiniteSet M F) :
    ∃ D, J.G.subgroup D ∧ M.sub F D ∧ FiniteSet M D := by
  obtain ⟨U,V,c,d,f,g,k⟩ := J.finite_axes sub fin
  obtain ⟨Z,z⟩ := M.cartesian V P.p.val
  obtain ⟨B,b⟩ := M.cartesian U Z
  have s := finite_mult b f (finite_mult z g (finite_of_le (M.refl_bound _) P.p.nat))
  obtain ⟨D,e⟩ := M.defineSet J.G.carrier (fun x => M.mem x B) (by ev16410)
  have test (a : Triple E) :
      M.mem a.code D ↔ M.mem a.x.code U ∧ M.mem a.y.code V := by
    apply (e _).trans
    constructor
    · rintro ⟨_,p⟩
      obtain ⟨x,w,u,v,h⟩ := (b _).mp p
      obtain ⟨y,l,q,_,rfl⟩ := (z _).mp v
      obtain ⟨rfl,t⟩ := ordered_inj (M := M) h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
      exact ⟨u,q⟩
    · exact fun ⟨u,v⟩ => ⟨J.carrier.on _,(b _).mpr
        ⟨_,_,u,(z _).mpr ⟨_,_,v,a.z.lt,rfl⟩,rfl⟩⟩
  have low : M.sub D J.G.carrier := fun _ p => ((e _).mp p).1
  refine ⟨D,⟨low,?_,?_,?_⟩,?_,finite_sub (fun _ p => ((e _).mp p).2) s⟩
  · rw [J.unit]
    exact (test _).mpr ⟨c.1,d.1⟩
  · intro x u
    obtain ⟨a,rfl⟩ := (J.carrier _).mp (low _ u)
    obtain ⟨i,j⟩ := (test a).mp u
    rw [J.inv]
    exact (test _).mpr ⟨c.2.2 a.x i,d.2.2 a.y j⟩
  · intro x y u v
    obtain ⟨a,rfl⟩ := (J.carrier _).mp (low _ u)
    obtain ⟨b,rfl⟩ := (J.carrier _).mp (low _ v)
    obtain ⟨i,j⟩ := (test a).mp u
    obtain ⟨l,m⟩ := (test b).mp v
    rw [J.mul]
    exact (test _).mpr ⟨c.2.1 a.x b.x i l,d.2.1 a.y b.y j m⟩
  · intro x u
    obtain ⟨a,rfl⟩ := (J.carrier _).mp (sub _ u)
    exact (test _).mpr (k _ u)

end Realizes
end IU16410.Vec
