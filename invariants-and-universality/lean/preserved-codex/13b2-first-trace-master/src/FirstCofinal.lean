import FirstInternalFilter
/-! A second route starts with a particular H coded in V. Schedule its
principal cones to obtain an internal cofinal sequence for that very H. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {U X S H w p f : V.obj}

theorem cone_schedule (g : FilterOver V U S H) (m : V.Map w V.omega H) :
    ∃ b, V.Map b V.omega (V.power H) ∧ ∀ i, V.mem i V.omega →
      DenseIn V H (V.app b i) ∧ ∀ x, V.mem x (V.app b i) → V.sub (V.app w i) x := by
  obtain ⟨R,t⟩ := V.relate V.omega (V.power H) (push w (V.env H))
    (fun a => ∃ p, V.atPair (a 2) (a 0) p ∧
      ∀ x, V.mem x (a 1) ↔ V.mem x (a 3) ∧ V.sub p x) (by int16410)
  change V.Rel V.omega (V.power H) R (fun i D => ∃ p, V.atPair w i p ∧
    ∀ x, V.mem x D ↔ V.mem x H ∧ V.sub p x) at t
  obtain ⟨b,k,l⟩ := select t (fun i hi => by
    obtain ⟨D,d⟩ := V.cut H (V.env (V.app w i)) (fun a => V.sub (a 1) (a 0)) (by int16410)
    exact ⟨D,(V.laws.power_spec _ _).mpr (fun _ e => ((d _).mp e).1),_,(m.2 _ hi).2,d⟩)
  refine ⟨b,k,?_⟩
  intro i hi
  obtain ⟨q,u,z⟩ := l _ hi
  have eq := map_at m u
  subst q
  refine ⟨⟨fun _ t => ((z _).mp t).1,?_⟩,fun _ t => ((z _).mp t).2⟩
  intro x hx
  obtain ⟨r,y,v,j⟩ := g.directed _ _ hx (m.2 _ hi).1
  exact ⟨_,(z _).mpr ⟨y,j⟩,v⟩

theorem cofinal_enumerated (s : V.sub S (pres V).carrier) (g : FilterOver V U S H)
    (hp : V.mem p H) (m : V.Map w V.omega H) (o : V.Onto w V.omega H) :
    ∃ f, Desc V f ∧ V.Map f V.omega S ∧ V.app f V.empty = p ∧ Generates V S H f := by
  obtain ⟨b,k,d⟩ := cone_schedule g m
  obtain ⟨f,v,firstEq,l⟩ := run_schedule k hp
  have rows : V.Map f V.omega S := ⟨v.1,fun _ h => ⟨g.sub _ (v.2 _ h).1,(v.2 _ h).2⟩⟩
  have broad : V.Map f V.omega (pres V).carrier :=
    ⟨v.1,fun _ h => ⟨s _ (rows.2 _ h).1,(v.2 _ h).2⟩⟩
  refine ⟨f,⟨broad,fun i hi => (l i hi).1⟩,rows,firstEq,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := o x hx
    have z := V.laws.infinity.1.2 _ hi
    exact ⟨g.sub _ hx,_,z,((pres V).valid _).mp (broad.2 _ z).1,
      ((pres V).valid _).mp (s _ (g.sub _ hx)),(d i hi).2 _ ((l i hi).2 (d i hi).1)⟩
  · rintro ⟨hx,n,hn,j⟩
    exact g.weaker _ _ (v.2 n hn).1 hx j.2.2

theorem coded_cofinal (r : Roster V U X S) (small : Count V U)
    (g : FilterOver V U S H) (hp : V.mem p H) :
    ∃ f, Desc V f ∧ V.Map f V.omega S ∧ V.app f V.empty = p ∧ Generates V S H f := by
  have hU : V.sub H U := fun _ t => r.model.transitive _ r.order _ (g.sub _ t)
  obtain ⟨w,m,o⟩ := onto_of_small (trans (sub_bound hU) small) g.nonempty
  exact cofinal_enumerated r.sub g hp m o

end IU13B2.Dyadic.FirstTrace
