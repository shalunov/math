import NativeCapture1634

/-! Assign a fresh row to every input of the prospective binary guest
outside the support of the actual host's decision table. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {F S E : V.obj} {G : Set V.obj} {o : V.obj}

theorem miss_list (v : Scale V) (s : V.AtMost S V.omegaTwo) :
    ∃ F, V.Map F V.omegaTwo v.c ∧ V.InjOn F V.omegaTwo ∧
      ∀ i, V.mem i V.omegaTwo → ¬V.mem (V.app F i) S := by
  obtain ⟨X,x⟩ := V.defineSet v.c (fun i => ¬V.mem i S) (by slots1634)
  obtain ⟨a,j,e⟩ := V.laws.choice X
  have le : V.sub V.omegaTwo a := by
    rcases ord_compare j (inf_two V).1.1 with h|h
    · exact h
    have sz := IU16410.ZFCModel.trans (IU16410.small_of_equinum e)
      (sub_bound ((inf_two V).1.1.1 _ h))
    apply False.elim
    apply smaller v.third.1.1 v.third.1.2.1
    apply IU16410.ZFCModel.trans (sub_bound ?_) (join_bound (inf_two V) s sz)
    intro z hz
    rw [join_iff]
    by_cases u : V.mem z S
    · exact .inl u
    exact .inr ((x _).mpr ⟨hz,u⟩)
  obtain ⟨F,m,l⟩ := IU16410.ZFCModel.trans (sub_bound le) (sym_bound e)
  exact ⟨F,⟨m.1,fun _ h => ⟨((x _).mp (m.2 _ h).1).1,(m.2 _ h).2⟩⟩,l,
    fun _ h => ((x _).mp (m.2 _ h).1).2⟩

structure Host (D : Orders v) (g : Generic D.plain G) (o : V.obj) (e : g.Domain)
    (F T : V.obj) : Prop where
  map : V.Map F V.omegaTwo v.c
  inj : V.InjOn F V.omegaTwo
  read : ∀ i j, V.mem i V.omegaTwo → V.mem j V.omegaTwo →
    ((carrier D.ground_codes.plain g o).atPair e (inc g o i) (inc g o j) ↔
      ∃ q ∈ G, V.atPair T (V.ordered i j) q)
  avoids : ∀ i, V.mem i V.omegaTwo → ∀ u w q,
    V.atPair T (V.ordered u w) q → ¬V.mem (V.app F i) (dom V q)

theorem host (D : Orders v) (g : Generic D.plain G) (h : o ∈ G) (e : g.Domain) :
    ∃ F T, Host D g o e F T := by
  obtain ⟨C,_,d,_⟩ := D.ground_codes.plain
  obtain ⟨B,b⟩ := V.cartesian V.omegaTwo V.omegaTwo
  obtain ⟨W,w⟩ := V.cartesian B C
  obtain ⟨T,sub,l,j⟩ := nice_table D.ground_codes.plain (plain_chain D).2 (inf_two V)
    (square (inf_two V) b) d w g o e
  obtain ⟨Y,y,k⟩ := image_sub (fieldDF V true) T C (by
    intro t ht
    obtain ⟨a,q,_,u,rfl⟩ := (w _).mp (sub _ ht)
    change V.mem (π₁ V (V.ordered a q)) C
    rwa [π₁_pair])
  have ok : ∀ q, V.mem q Y → D.plain.valid q := by
    intro q hq
    obtain ⟨_,u,rfl⟩ := (y _).mp hq
    obtain ⟨a,q,_,v,rfl⟩ := (w _).mp (sub _ u)
    change D.plain.valid (π₁ V (V.ordered a q))
    rw [π₁_pair]
    exact (d _).mp v
  obtain ⟨Z,z,f⟩ := footprint (inf_two V) (IU16410.ZFCModel.trans k l) ok
  obtain ⟨F,m,i,r⟩ := miss_list v z
  refine ⟨F,T,m,i,?_,?_⟩
  · intro x y hx hy
    unfold IU16410.Sets.atPair
    rw [←inc_ordered D.ground_codes.plain g h]
    exact j _ ((b _).mpr ⟨_,_,hx,hy,rfl⟩)
  · intro x hx _ _ q ht t
    exact r _ hx (f _ ((y _).mpr ⟨_,ht,π₁_pair _ _ _⟩) _ t)

theorem choose_unseen (m : V.Map F V.omegaTwo v.c) (j : V.InjOn F V.omegaTwo)
    (s : V.AtMost S V.omegaOne) : ∃ i, V.mem i V.omegaTwo ∧ ¬V.mem (V.app F i) S := by
  by_contra no
  have k : V.AtMost V.omegaTwo S := ⟨F,⟨m.1,fun _ h =>
    ⟨Classical.byContradiction fun n => no ⟨_,h,n⟩,(m.2 _ h).2⟩⟩,j⟩
  exact smaller V.laws.omegaTwo_spec.1 V.laws.omegaTwo_spec.2.1 (IU16410.ZFCModel.trans k s)

end Lock
end
end IU1634.Native
