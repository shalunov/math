module
public import PacketGraftExact
public import PacketReadbackExact

@[expose] public section
open scoped Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.MenuGraft
open PacketGraft PacketGraft.Graft CountablePackets
noncomputable section
variable {I : Type u} {X B : I → Type u} (D : Graft I X B)

abbrev ChildAt (x : D.Points) := {i : I // D.up i = some x}
abbrev Slot (x : D.Points) := {i : I // i = x.1 ∨ D.up i = some x}

theorem slot_count {q : Cardinal.{u}} (hq : ℵ₀ ≤ q) (x : D.Points)
    (h : Cardinal.mk (ChildAt D x) ≤ q) : Cardinal.mk (Slot D x) ≤ q := by
  classical
  let f (i : Slot D x) : Option (ChildAt D x) :=
    if hi : i.val = x.1 then none else some ⟨i.val,i.property.resolve_left hi⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_cases hi : i.val = x.1 <;> by_cases hj : j.val = x.1
    · exact hi.trans hj.symm
    · simp [f,hi,hj] at he
    · simp [f,hi,hj] at he
    · simpa [f,hi,hj] using he
  apply (Cardinal.mk_le_of_injective hf).trans
  rw [Cardinal.mk_option]
  exact (add_le_add_left h 1).trans_eq (Cardinal.add_one_eq hq)

theorem degree_le_slots (x : D.Points) :
    valency D.gluedSystem.graph x ≤ Cardinal.mk (Σ i : Slot D x, X i.val) := by
  classical
  have choices (y : D.gluedSystem.graph.neighborSet x) :
      ∃ (i : Slot D x) (z : X i.val), D.point i.val z = y.val := by
    obtain ⟨⟨i,b⟩,hb⟩ := iSup_adj.mp y.property
    change (((D.localSys i).piece b).map (D.pointIn i)).Adj x y.val at hb
    obtain ⟨u,z,_,hu,hz⟩ := (SimpleGraph.map_adj (D.pointIn i) _ _ _).mp hb
    by_cases hi : i = x.1
    · exact ⟨⟨i,Or.inl hi⟩,z,hz⟩
    · rcases x with ⟨j,w⟩
      exact ⟨⟨i,Or.inr (D.foreign_point_requires_up hi hu)⟩,z,hz⟩
  choose i z hz using choices
  let f (y : D.gluedSystem.graph.neighborSet x) : Σ i : Slot D x, X i.val := ⟨i y,z y⟩
  apply Cardinal.mk_le_of_injective (f := f)
  intro y z he
  exact Subtype.ext ((hz y).symm.trans
    ((congrArg (fun p : Σ i : Slot D x, X i.val => D.point p.1.val p.2) he).trans (hz z)))

theorem degree_le_at_exit (x : D.Points) (q : Cardinal.{u}) (hq : ℵ₀ ≤ q)
    (hOwn : Cardinal.mk (X x.1) ≤ q) (hCount : Cardinal.mk (ChildAt D x) ≤ q)
    (hSize : ∀ i : ChildAt D x, Cardinal.mk (X i.val) ≤ q) :
    valency D.gluedSystem.graph x ≤ q := by
  have hW (i : Slot D x) : Cardinal.mk (X i.val) ≤ q := by
    rcases i.property with h|h
    · exact h.symm ▸ hOwn
    · exact hSize ⟨i.val,h⟩
  apply (degree_le_slots D x).trans
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ (fun _ => q) hW).trans (by
    rw [Cardinal.sum_const']
    exact (mul_le_mul' (slot_count D hq x hCount) le_rfl).trans_eq (Cardinal.mul_eq_self hq))

theorem at_least_children (x : D.Points)
    (hPort : ∀ i : ChildAt D x, ∃ p : X i.val, some p = D.port i.val ∧
      ∃ y : X i.val, (D.localSys i.val).graph.Adj p y) :
    Cardinal.mk (ChildAt D x) ≤ valency D.gluedSystem.graph x := by
  classical
  choose p hp y hy using hPort
  have hOwner (i : ChildAt D x) : some (y i) ≠ D.port i.val :=
    fun h => (hy i).ne (Option.some.inj ((hp i).trans h.symm))
  let f (i : ChildAt D x) : D.gluedSystem.graph.neighborSet x :=
    ⟨D.pointIn i.val (y i),by
      have hx := D.point_external (hp i)
      have he : D.pointIn i.val (p i) = x := Option.some.inj (hx.symm.trans i.property)
      obtain ⟨b,h⟩ := iSup_adj.mp (hy i)
      have hA : D.gluedSystem.graph.Adj (D.pointIn i.val (p i)) (D.pointIn i.val (y i)) :=
        iSup_adj.mpr ⟨⟨i.val,b⟩,(D.glued_local_edges_exact i.val b (p i) (y i)).mpr h⟩
      change D.gluedSystem.graph.Adj x (D.pointIn i.val (y i))
      exact (congrArg (fun z => D.gluedSystem.graph.Adj z (D.pointIn i.val (y i))) he).mp hA⟩
  have hv (i : ChildAt D x) : (f i).val.1 = i.val :=
    congrArg Sigma.fst (D.point_owned ⟨y i,hOwner i⟩)
  exact Cardinal.mk_le_of_injective (f := f) (fun i j he =>
    Subtype.ext ((hv i).symm.trans ((congrArg (fun z : D.gluedSystem.graph.neighborSet x =>
      z.val.1) he).trans (hv j))))

theorem exit_degree_exact (x : D.Points) (q : Cardinal.{u}) (hq : ℵ₀ ≤ q)
    (hOwn : Cardinal.mk (X x.1) ≤ q) (hCount : Cardinal.mk (ChildAt D x) = q)
    (hSize : ∀ i : ChildAt D x, Cardinal.mk (X i.val) ≤ q)
    (hPort : ∀ i : ChildAt D x, ∃ p : X i.val, some p = D.port i.val ∧
      ∃ y : X i.val, (D.localSys i.val).graph.Adj p y) :
    valency D.gluedSystem.graph x = q :=
  (degree_le_at_exit D x q hq hOwn hCount.le hSize).antisymm
    (hCount.symm.trans_le (at_least_children D x hPort))

/-- For unchanged owned stars both their forced exact valency and the
stronger onto-star assertion are actual ambient conclusions. -/
theorem closed_degree_exact (x : D.Points) (h : ∀ i : I, D.up i ≠ some x) :
    valency D.gluedSystem.graph x = valency (D.localSys x.1).graph x.2.val := by
  classical
  let e := D.pointIn x.1
  have he : e x.2.val = x := D.point_owned x.2
  have hl := D.closed_owned_star x.2 h
  let f (y : (D.localSys x.1).graph.neighborSet x.2.val) :
      D.gluedSystem.graph.neighborSet (e x.2.val) :=
    ⟨e y.val,by
      obtain ⟨b,hb⟩ := iSup_adj.mp y.property
      exact iSup_adj.mpr ⟨⟨x.1,b⟩,(D.glued_local_edges_exact x.1 b _ _).mpr hb⟩⟩
  refine (congrArg (valency D.gluedSystem.graph) he.symm).trans ?_
  apply (Cardinal.mk_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · exact fun _ _ h => Subtype.ext (e.injective
      (congrArg (fun z : D.gluedSystem.graph.neighborSet (e x.2.val) => z.val) h))
  · rintro ⟨y,hy⟩
    rw [← hl] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨⟨z,hz⟩,rfl⟩

theorem glued_size_arbitrary {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hI : Cardinal.mk I ≤ κ) (hX : ∀ i, Cardinal.mk (X i) ≤ κ) :
    Cardinal.mk D.Points ≤ κ := by
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ (fun _ => κ)
    (fun i : I => (Cardinal.mk_subtype_le _).trans (hX i))).trans (by
      rw [Cardinal.sum_const']
      exact (mul_le_mul' hI le_rfl).trans_eq (Cardinal.mul_eq_self hκ))

#print axioms degree_le_at_exit
#print axioms at_least_children
#print axioms exit_degree_exact
#print axioms closed_degree_exact
#print axioms glued_size_arbitrary
end
end IU.Root.BlockIncidence.MenuGraft
