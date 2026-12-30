import SharpActualEMNamedSets
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A x y P r : V.obj} {w v : Nat → V.obj}


theorem sharp_actual_em_named_stock (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (A : V.obj) :
    sharpEMName V A w (w 0) := by
  have tag := sharpEMName.tag V A w
  have zero : sharpEMName V A w V.empty := tag 0
  have tail := ((tag 5).pair (tag 6)).pair ((tag 7).pair (tag 7))
  have child : sharpEMName V A w (sharpChildrenTags V) := tail.sUnion
  have masks : sharpEMName V A w (sharpLiteralMasks V) :=
    (((zero.pair ((tag 0).pair (tag 1))).pair
      (((tag 2).pair (tag 3)).pair ((tag 4).pair (tag 4)))).pair (tail.pair tail)).sUnion.sUnion
  obtain ⟨φ,h⟩ := sharp_actual_em_common_stock V
  refine .of_members (v := push V.omega (push (sharpChildrenTags V) (V.env (sharpLiteralMasks V))))
    (fun _ d => d.slots 0) ?_ φ ?_
  · intro n
    rcases n with _|_|n
    · exact sharpEMName.naturals V A w
    · exact child
    · exact masks
  exact fun U d => h _ _ _ d.tr d.omega (child.1 U d) (masks.1 U d) p stock

theorem sharp_actual_em_named_atom (c : sharpEMName V A w (w 0)) (m n : Nat)
    (g : V.Rel (w 0) V.omega (w m) (sharpRootRead V (sharpTag V n))) :
    sharpEMName V A w (w m) := by
  obtain ⟨φ,h⟩ := sharp_actual_em_common_atom V
  refine .of_members (v := push (w 0) (push V.omega (V.env (sharpTag V n))))
    (fun _ d => d.slots m) ?_ φ (fun _ d => h _ _ _ n d.tr d.omega (d.slots 0) g)
  intro i
  rcases i with _|_|i
  · exact c
  · exact sharpEMName.naturals V A w
  · exact sharpEMName.tag V A w n

theorem sharp_actual_em_named_child (c : sharpEMName V A w (w 0)) (m n : Nat)
    (g : V.Rel (w 0) (w 0) (w m) (sharpChildRead V (sharpTag V n))) :
    sharpEMName V A w (w m) := by
  obtain ⟨φ,h⟩ := sharp_actual_em_common_child V
  have tag := sharpEMName.tag V A w n
  refine .of_members (v := push (w 0) (V.env (sharpTag V n)))
    (fun _ d => d.slots m) ?_ φ (fun U d => h _ _ _ n d.tr (tag.1 U d) (d.slots 0) g)
  intro i
  cases i
  · exact c
  · exact tag

/-- Every slot of the actual padded parser can be named uniformly
with just the same mark, including the nonstandard stock and edges. -/
theorem sharp_actual_em_named_grammar (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (g : SharpEMGrammarAt V A w r) :
    ∀ n, sharpEMName V A w (w n) := by
  have c := sharp_actual_em_named_stock p stock A
  have atom := sharp_actual_em_named_atom c
  have child := sharp_actual_em_named_child c
  have ze : sharpEMName V A w V.empty := sharpEMName.tag V A w 0
  intro n
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|n
  · exact c
  · rw [g.omega]
    exact sharpEMName.naturals V A w
  · exact g.zero.symm ▸ ze
  · exact atom 3 0 g.el
  · exact atom 4 1 g.er
  · exact atom 5 2 g.ml
  · exact atom 6 3 g.mr
  · exact atom 7 4 g.mk
  · rw [g.marked]
    exact ⟨fun _ d => d.mark,.eq 0 1,fun _ _ _ _ => Iff.rfl⟩
  · exact child 9 5 g.fl
  · exact child 10 6 g.fr
  · exact child 11 7 g.body
  · rw [g.tail]
    exact ze

end IU13B2.Dyadic.InternalTree.Loom
