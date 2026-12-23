module
public import JointGroupsHostTableExact

@[expose] public section
open scoped Cardinal Classical commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section
variable {p : ℕ} {D : Type u} [Group D]
variable {a b : Cardinal.{u}}

abbrev ResidueTable (p : ℕ) (a : Cardinal.{u}) := TableCode (ULift.{u} (CoherentScalars p)) a

def matrixOf (A : ResidueTable p a) := fun (i : A.rows) (j : A.cols) => (A.val i j).down

theorem matrixOf_size (hp : p ≠ 0) (ha : ℵ₀ ≤ a) (A : ResidueTable p a) :
    Cardinal.mk (MatrixGroup (matrixOf A)) ≤ a :=
  mk_matrix_group_le hp _ ha
    ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a))
    ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a))

def matrixDerivedEmbedding (A : ResidueTable p a)
    (e : Multiplicative (Pp p) →* D) : commutator (MatrixGroup (matrixOf A)) →* D :=
  e.comp ((MonoidHom.ofInjective (PairingGroup.centerEmbedding_injective
      (t:=matrixPair (matrixOf A)))).symm.toMonoidHom.comp
      (Subgroup.inclusion (PairingGroup.commutator_le_centerEmbedding (t:=matrixPair (matrixOf A)))))

theorem matrixDerivedEmbedding_injective (A : ResidueTable p a)
    (e : Multiplicative (Pp p) →* D) (he : Function.Injective e) :
    Function.Injective (matrixDerivedEmbedding A e) :=
  he.comp (((MonoidHom.ofInjective (PairingGroup.centerEmbedding_injective
      (t:=matrixPair (matrixOf A)))).symm.injective).comp (Set.inclusion_injective (PairingGroup.commutator_le_centerEmbedding (t:=matrixPair (matrixOf A)))))

def guestGroup (hp : p ≠ 0) (ha : ℵ₀ ≤ a) (A : ResidueTable p a) (e : Multiplicative (Pp p) →* D) (he : Function.Injective e) :
    DerivedCode D a :=
  ⟨⟨normalGroup _ (matrixOf_size hp ha A),
     normalGroup_classTwo (matrixOf_size hp ha A) PairingGroup.classTwo⟩,
   normalGroup_derivedFits (matrixOf_size hp ha A)
     (matrixDerivedEmbedding A e) (matrixDerivedEmbedding_injective A e he)⟩

theorem actual_matrix_receives (hp : p ≠ 0) (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (A : ResidueTable p a) (H : ClassTwoCode b)
    (e : Multiplicative (Pp p) →* D) (he : Function.Injective e)
    (h : (guestGroup hp ha A e he).val.val.receives H.val) :
    TableReceives A (hostTable H.val hb hp) := by
  let : Group (guestGroup hp ha A e he).val.val.verts := (guestGroup hp ha A e he).val.val.group
  let : Group H.val.verts := H.val.group
  obtain ⟨f,hf⟩ := h
  let : Group (normalGroup (MatrixGroup (matrixOf A)) (matrixOf_size hp ha A)).verts :=
    (normalGroup (MatrixGroup (matrixOf A)) (matrixOf_size hp ha A)).group
  let g₀ := normalGroupIso (matrixOf_size hp ha A)
  let g : MatrixGroup (matrixOf A) →* H.val.verts := f.comp g₀.toMonoidHom
  have hg : Function.Injective g := hf.comp g₀.injective
  let row : A.rows ↪ (hostTable H.val hb hp).rows :=
    ⟨fun i => hostRow H.val (g (rowUnit (matrixOf A) i)),
      (hostRow H.val).injective.comp (hg.comp (rowUnit_injective (matrixOf A)))⟩
  let col : A.cols ↪ (hostTable H.val hb hp).cols :=
    ⟨fun j => hostCol H.val hb (g (firstCol (matrixOf A) j),g (secondCol (matrixOf A) j)),
      fun _ _ hs => firstCol_injective (matrixOf A)
        (hg (congrArg Prod.fst ((hostCol H.val hb).injective hs)))⟩
  refine ⟨row,col,fun i j => ?_⟩
  have hw := hostTable_read H hb hp (g (rowUnit (matrixOf A) i))
    (g (firstCol (matrixOf A) j)) (g (secondCol (matrixOf A) j)) (matrixOf A i j)
    (fun n => (matrixPair_ratio (matrixOf A) hp i j n).map g hg)
  exact hw.trans (ULift.up_down _)

theorem group_cover_reads_table (hp : p ≠ 0) {I : Type u} (J : ExceptionIdeal I) {a b : I → Cardinal.{u}}
    (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (e : Multiplicative (Pp p) →* D)
    (he : Function.Injective e) (q : Cardinal.{u}) :
    groupCoverExternal J D a b q → TableCover J (fun _ => ULift.{u} (CoherentScalars p)) a b q := by
  exact joint_cover_of_coding J (fun i A => guestGroup hp (ha i) A e he)
    (fun i H => hostTable H.val (hb i) hp)
    (fun i A H h => actual_matrix_receives hp (ha i) (hb i) A H e he h) q

#print axioms group_cover_reads_table
end
end IU.Root.Ch17.JointGroups
