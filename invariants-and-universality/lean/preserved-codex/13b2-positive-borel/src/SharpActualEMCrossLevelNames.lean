import SharpActualEMCrossLevelSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A U x y P r : V.obj} {w : Nat → V.obj}

def sharpEMCrossOmegaFormula : Formula := sharpEMOmegaFormula

theorem sharp_actual_em_cross_level_omega (tr : V.isTrans U) (wu : V.mem V.omega U) (A : V.obj) :
    ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun t => V.mem t U) (push z (V.env A)) sharpEMCrossOmegaFormula ↔
        z = V.omega) :=
  fun _ zu => sharp_actual_em_omega_formula tr wu zu _

noncomputable section
namespace EMCrossSyntax

def pair (p q : Formula) :=
  byMembers (Classical.choose ((emCrossCommon.equal 0 1).either (emCrossCommon.equal 0 2)))
    (push p (fun _ => q))
def union (p : Formula) :=
  byMembers (sharpFEx (sharpFAnd (.mem 0 2) (.mem 1 0))) (fun _ => p)
def tag (n : Nat) := Classical.choose (emCrossCommon.numeral n 0)

theorem Name.pair {p q : Formula} (d : SharpEMNameDomain V A w U)
    (a : Name V U A x p) (b : Name V U A y q) :
    Name V U A (V.pair x y) (pair p q) := by
  let t := push x (V.env y)
  have ht (i) : Name V U A (t i) (push p (fun _ => q) i) := by
    cases i
    · exact a
    · exact b
  refine .of_members d.tr d.mark (d.cl.pair _ _ a.1 b.1) ht _ ?_
  intro z zu
  rw [V.laws.pair_spec]
  apply Classical.choose_spec ((emCrossCommon.equal 0 1).either (emCrossCommon.equal 0 2)) V U d.tr
  intro i
  cases i with
  | zero => exact zu
  | succ i => exact (ht i).1

theorem Name.union {p : Formula} (d : SharpEMNameDomain V A w U)
    (a : Name V U A x p) : Name V U A (V.sUnion x) (union p) := by
  refine .of_members (v := V.env x) (r := fun _ => p) d.tr d.mark (d.cl.sUnion _ a.1) (fun _ => a)
    (sharpFEx (sharpFAnd (.mem 0 2) (.mem 1 0))) ?_
  intro z _
  simp only [sharp_sat_exist_class,sharp_sat_and_class,V.laws.union_spec]
  exact ⟨fun ⟨t,_,tx,zt⟩ => ⟨t,tx,zt⟩,fun ⟨t,tx,zt⟩ => ⟨t,d.tr _ a.1 _ tx,tx,zt⟩⟩

theorem name_tag (d : SharpEMNameDomain V A w U) (n : Nat) :
    Name V U A (sharpTag V n) (tag n) := by
  refine ⟨d.tr _ d.omega _ (emCompiler_sharp_tag_natural V n),?_⟩
  intro z zu
  apply Classical.choose_spec (emCrossCommon.numeral n 0) V U d.tr
  intro i
  cases i
  · exact zu
  · exact d.mark

theorem name_omega (d : SharpEMNameDomain V A w U) :
    Name V U A V.omega sharpEMCrossOmegaFormula :=
  ⟨d.omega,sharp_actual_em_cross_level_omega d.tr d.omega A⟩

def tailTags := pair (pair (tag 5) (tag 6)) (pair (tag 7) (tag 7))
def children := union tailTags
def masks := union (union (pair
    (pair (pair (tag 0) (pair (tag 0) (tag 1))) (pair (pair (tag 2) (tag 3)) (pair (tag 4) (tag 4))))
    (pair tailTags tailTags)))

def stockFormula := byMembers (Classical.choose sharp_actual_em_cross_common_stock)
  (push sharpEMCrossOmegaFormula (push children (fun _ => masks)))
def atomFormula (n : Nat) := byMembers (Classical.choose sharp_actual_em_cross_common_atom)
  (push stockFormula (push sharpEMCrossOmegaFormula (fun _ => tag n)))
def childFormula (n : Nat) := byMembers (Classical.choose sharp_actual_em_cross_common_child)
  (push stockFormula (fun _ => tag n))

theorem name_stock (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (d : SharpEMNameDomain V A w U) :
    Name V U A (w 0) stockFormula := by
  have t := name_tag d
  have tail := ((t 5).pair d (t 6)).pair d ((t 7).pair d (t 7))
  have child : Name V U A (sharpChildrenTags V) children := tail.union d
  have mask : Name V U A (sharpLiteralMasks V) masks :=
    (((((t 0).pair d ((t 0).pair d (t 1))).pair d
      (((t 2).pair d (t 3)).pair d ((t 4).pair d (t 4)))).pair d (tail.pair d tail)).union d).union d
  refine .of_members (v := push V.omega (push (sharpChildrenTags V) (V.env (sharpLiteralMasks V))))
    (r := push sharpEMCrossOmegaFormula (push children (fun _ => masks)))
    d.tr d.mark (d.slots 0) ?_ _ (Classical.choose_spec sharp_actual_em_cross_common_stock
      V U P (w 0) d.tr d.omega child.1 mask.1 p stock)
  intro n
  rcases n with _|_|n
  · exact name_omega d
  · exact child
  · exact mask

theorem name_atom (d : SharpEMNameDomain V A w U) (c : Name V U A (w 0) stockFormula) (m n : Nat)
    (g : V.Rel (w 0) V.omega (w m) (sharpRootRead V (sharpTag V n))) :
    Name V U A (w m) (atomFormula n) := by
  refine .of_members (v := push (w 0) (push V.omega (V.env (sharpTag V n))))
    (r := push stockFormula (push sharpEMCrossOmegaFormula (fun _ => tag n)))
    d.tr d.mark (d.slots m) ?_ _ (Classical.choose_spec sharp_actual_em_cross_common_atom
      V U _ _ n d.tr d.omega (d.slots 0) g)
  intro i
  rcases i with _|_|i
  · exact c
  · exact name_omega d
  · exact name_tag d n

theorem name_child (d : SharpEMNameDomain V A w U) (c : Name V U A (w 0) stockFormula) (m n : Nat)
    (g : V.Rel (w 0) (w 0) (w m) (sharpChildRead V (sharpTag V n))) :
    Name V U A (w m) (childFormula n) := by
  refine .of_members (v := push (w 0) (V.env (sharpTag V n)))
    (r := push stockFormula (fun _ => tag n)) d.tr d.mark (d.slots m) ?_ _
    (Classical.choose_spec sharp_actual_em_cross_common_child V U _ _ n d.tr
      (name_tag d n).1 (d.slots 0) g)
  intro i
  cases i
  · exact c
  · exact name_tag d n

end EMCrossSyntax
open EMCrossSyntax

/-- These ordinary formulas do not depend on a model, grammar, rank,
mark, or carrier. Slot 8 reads the given mark. -/
def sharpEMCrossSlotFormula : Nat → Formula
  | 0 => stockFormula
  | 1 => sharpEMCrossOmegaFormula
  | 2 => EMCrossSyntax.tag 0
  | 3 => atomFormula 0
  | 4 => atomFormula 1
  | 5 => atomFormula 2
  | 6 => atomFormula 3
  | 7 => atomFormula 4
  | 8 => .eq 0 1
  | 9 => childFormula 5
  | 10 => childFormula 6
  | 11 => childFormula 7
  | _ => EMCrossSyntax.tag 0

theorem sharp_actual_em_cross_grammar_slot (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (g : SharpEMGrammarAt V A w r)
    (d : SharpEMNameDomain V A w U) (n : Nat) :
    ∀ z, V.mem z U → (sharpClassSat V.mem (fun t => V.mem t U)
      (push z (V.env A)) (sharpEMCrossSlotFormula n) ↔ z = w n) := by
  have c := name_stock p stock d
  have atom := name_atom d c
  have child := name_child d c
  have ze : Name V U A V.empty (EMCrossSyntax.tag 0) := name_tag d 0
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|n
  · exact c.2
  · rw [g.omega]
    exact (name_omega d).2
  · rw [g.zero]
    exact ze.2
  · exact (atom 3 0 g.el).2
  · exact (atom 4 1 g.er).2
  · exact (atom 5 2 g.ml).2
  · exact (atom 6 3 g.mr).2
  · exact (atom 7 4 g.mk).2
  · rw [g.marked]
    exact fun _ _ => Iff.rfl
  · exact (child 9 5 g.fl).2
  · exact (child 10 6 g.fr).2
  · exact (child 11 7 g.body).2
  · rw [g.tail]
    exact ze.2

end
end IU13B2.Dyadic.InternalTree.Loom
