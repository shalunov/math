import IUGregoryActualBoundedTypedConnectiveTruth
import IUGregoryActualRecursiveConnectiveBranches
import IUGregoryActualDirectPhysicalChildSets
import IUGregoryActualCanonicalFormulaRepresentatives

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawPhysicalSyntaxRewriteStep {D : Type u} (R : D→D→Prop)
    (neg binder all : D) (atomic : D→D→D→Prop) (x c g y w : D) : Prop :=
  ((∀ z,¬R z c) ∧ atomic x y w) ∨
  (∃ b,ModelsSetPair R x neg b ∧ (∀ z,R z c ↔ z=b) ∧ RawRunValue R g b w ∧ ModelsSetPair R y neg w) ∨
  (∃ b,ModelsSetPair R x binder b ∧ (∀ z,R z c ↔ z=b) ∧ RawRunValue R g b w ∧ ModelsSetPair R y binder w) ∨
  (ModelsSetPair R x all c ∧ RawRunImage R g w) ∧ ModelsSetPair R y all w

theorem RawPhysicalSyntaxRewriteStep.dependencies
    {D : Type u} {R : D→D→Prop} {neg binder all x c g y w : D} {atomic : D→D→D→Prop}
    (h : RawPhysicalSyntaxRewriteStep R neg binder all atomic x c g y w) :
    ∀ z,R z c→DirectPhysicalChild R neg binder all z x := by
  intro z hz
  rcases h with ⟨empty,_⟩|⟨b,hx,hc,_,_⟩|⟨b,hx,hc,_,_⟩|⟨⟨hx,_⟩,_⟩
  · exact (empty z hz).elim
  · exact Or.inl (((hc z).mp hz).symm ▸ hx)
  · exact Or.inr (Or.inl (((hc z).mp hz).symm ▸ hx))
  · exact Or.inr (Or.inr ⟨c,hx,hz⟩)

def SlotMappedTypedReadback {D : Type u} (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank)
    (base target : ℕ) (slots : ∀ d,Fin (base+d)→Fin (target+d))
    (I J : RelationTape D) (x y : ℕ) : Prop :=
  ∀ d,
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d x →
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (x+4) →
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) target d y ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (target+d) (y+4) ∧
    ∀ t : Fin (target+d)→D,
      OriginalPhysicalTrue (E:=E) nums target J d y t ↔
        OriginalPhysicalTrue (E:=E) nums base I d x (t∘slots d)

namespace SlotMappedTypedReadback

/-- One shared physical semantic induction step. The atomic clause
is the only language-specific proof. Unary uses the actual
last-slot identity, and conjunctions use exact physical graph
images, allowing coincident outputs without any injectivity. -/
theorem local_sound
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary base target : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (slots : ∀ d,Fin (base+d)→Fin (target+d)) {I J : RelationTape D}
    (snocLaw : ∀ d (t : Fin (target+d)→D) a,
      Fin.snoc t a ∘ slots (d+1) = Fin.snoc (t ∘ slots d) a)
    (atomic : ℕ→ℕ→ℕ→Prop)
    (atom_has_tag : ∀ x y w,atomic x y w→∃ m,ModelsSetPair (rawMem E) x (nums 0) m)
    (atom_read : ∀ d x y w k l (args : Fin k→Fin (base+d)),
      TypedRawAtomTape (E:=E) nums x (nums 0) l args→
      RawBank.OriginalNumeralSymbol nums k l→atomic x y w→
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) target d y ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (target+d) (y+4) ∧
      ∀ t : Fin (target+d)→D,OriginalPhysicalTrue (E:=E) nums target J d y t ↔
        OriginalPhysicalTrue (E:=E) nums base I d x (t∘slots d))
    {x c g y w : ℕ}
    (step : RawPhysicalSyntaxRewriteStep (rawMem E) (nums 1) (nums 2) (nums 3) atomic x c g y w)
    (graph : RawRunGraphOn (rawMem E) c g)
    (small : ∀ z v,RawRunValue (rawMem E) g z v→SlotMappedTypedReadback E nums B base target slots I J z v) :
    SlotMappedTypedReadback E nums B base target slots I J x y := by
  let R := rawMem E
  have ne (i j : ℕ) (e : i≠j) : nums i≠nums j := fun eq=>e (H.nat_injective eq)
  intro depth typed marked
  revert marked step
  cases typed with
  | @atomNode _ _ k raw args stamp =>
    intro step marked
    have oldHead := (parser.2 (base+depth) x).1 k raw args stamp
    have oldMark : RawBank.OriginalNumeralSymbol nums k raw := marked.root oldHead
    obtain ⟨_,hTag⟩ := stamp.has_tag
    rcases step with ⟨_,hAtom⟩|⟨_,hNeg,_,_,_⟩|⟨_,hB,_,_,_⟩|⟨⟨hAll,_⟩,_⟩
    · exact atom_read depth x y w k raw args stamp oldMark hAtom
    · exact (ne 0 1 (by decide) (hTag.components_unique hNeg).1).elim
    · exact (ne 0 2 (by decide) (hTag.components_unique hB).1).elim
    · exact (ne 0 3 (by decide) (hTag.components_unique hAll).1).elim
  | @negNode _ _ child hX oldTyped =>
    intro step marked
    rcases step with ⟨_,hAtom⟩|⟨b,hN,_,hv,hY⟩|
      ⟨_,hB,_,_,_⟩|⟨⟨hAll,_⟩,_⟩
    · obtain ⟨front,hFront⟩ := atom_has_tag _ _ _ hAtom
      exact (ne 1 0 (by decide) (hX.components_unique hFront).1).elim
    · have hEq : child=b := (hX.components_unique hN).2
      have hv' : RawRunValue R g child w := hEq.symm ▸ hv
      have head := (parser.2 (base+depth) x).2.1 child hX
      have oldMark := marked.below (m:=base+depth) (j:=child+4) (by simp only [RawBank.Depends,head])
      obtain ⟨newTyped,newMark,read⟩ := small child w hv' depth oldTyped oldMark
      refine ⟨.negNode hY newTyped,RawBank.mark_actual_unary_wrapper false parser hY newMark,?_⟩
      intro t
      rw [OriginalPhysicalTrue.neg_exact H parser tags hn hb hnb hY newTyped J t,
        OriginalPhysicalTrue.neg_exact H parser tags hn hb hnb hX oldTyped I (t∘slots depth)]
      exact not_congr (read t)
    · exact (ne 1 2 (by decide) (hX.components_unique hB).1).elim
    · exact (ne 1 3 (by decide) (hX.components_unique hAll).1).elim
  | @binderNode _ _ child hX oldTyped =>
    intro step marked
    rcases step with ⟨_,hAtom⟩|⟨_,hN,_,_,_⟩|
      ⟨b,hB,_,hv,hY⟩|⟨⟨hAll,_⟩,_⟩
    · obtain ⟨front,hFront⟩ := atom_has_tag _ _ _ hAtom
      exact (ne 2 0 (by decide) (hX.components_unique hFront).1).elim
    · exact (ne 2 1 (by decide) (hX.components_unique hN).1).elim
    · have hEq : child=b := (hX.components_unique hB).2
      have hv' : RawRunValue R g child w := hEq.symm ▸ hv
      have head := (parser.2 (base+depth) x).2.2.1 child hX
      have oldMark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+(depth+1)) (child+4) := by
        rw [← Nat.add_assoc]
        exact marked.below (by simp only [RawBank.Depends,head])
      obtain ⟨newTyped,newMark,read⟩ := small child w hv' (depth+1) oldTyped oldMark
      have newMark' : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (target+depth+1) (w+4) := by
        simpa only [Nat.add_assoc] using newMark
      refine ⟨.binderNode hY newTyped,RawBank.mark_actual_unary_wrapper true parser hY newMark',?_⟩
      intro t
      rw [OriginalPhysicalTrue.binder_exact H parser tags hn hb hnb hY newTyped J t,
        OriginalPhysicalTrue.binder_exact H parser tags hn hb hnb hX oldTyped I (t∘slots depth)]
      refine exists_congr (fun a=>?_)
      simpa only [snocLaw depth t a] using read (Fin.snoc t a)
    · exact (ne 2 3 (by decide) (hX.components_unique hAll).1).elim
  | @allNode _ _ children hX oldTyped =>
    intro step marked
    rcases step with ⟨_,hAtom⟩|⟨_,hN,_,_,_⟩|
      ⟨_,hB,_,_,_⟩|⟨⟨hAll,img⟩,hY⟩
    · obtain ⟨front,hFront⟩ := atom_has_tag _ _ _ hAtom
      exact (ne 3 0 (by decide) (hX.components_unique hFront).1).elim
    · exact (ne 3 1 (by decide) (hX.components_unique hN).1).elim
    · exact (ne 3 2 (by decide) (hX.components_unique hB).1).elim
    · have hEq : children=c := (hX.components_unique hAll).2
      have fromChild (a : ℕ) (ha : R a children) : R a c := hEq ▸ ha
      have toChild (a : ℕ) (ha : R a c) : R a children := hEq.symm ▸ ha
      obtain ⟨head,childIndex⟩ := (parser.2 (base+depth) x).2.2.2.1 children hX
      have oldMark (a : ℕ) (ha : R a children) :
          B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+depth) (a+4) := by
        apply marked.below
        simp only [RawBank.Depends,head]
        exact ⟨a,by simp [childIndex a,show rawMem E a children from ha]⟩
      have through (z v : ℕ) (row : RawRunValue R g z v) :
          TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) target depth v ∧
          B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (target+depth) (v+4) ∧
          ∀ t : Fin (target+depth)→D,
            OriginalPhysicalTrue (E:=E) nums target J depth v t ↔ OriginalPhysicalTrue (E:=E) nums base I depth z (t∘slots depth) := by
        have hz := toChild z (graph.argument_of_value row)
        exact small z v row depth (oldTyped z hz) (oldMark z hz)
      have newTyped (v : ℕ) (hv : R v w) :
          TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) target depth v := by
        obtain ⟨z,hz⟩ := (img.exact v).mp hv
        exact (through z v hz).1
      have newMark (v : ℕ) (hv : R v w) :
          B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (target+depth) (v+4) := by
        obtain ⟨z,hz⟩ := (img.exact v).mp hv
        exact (through z v hz).2.1
      refine ⟨.allNode hY newTyped,RawBank.mark_actual_conjunction_root parser hY newMark,?_⟩
      intro t
      rw [OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb hY newTyped J t,
        OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb hX oldTyped I (t∘slots depth)]
      constructor
      · intro good z hz
        obtain ⟨v,hv⟩ := graph.2 z (fromChild z hz)
        exact ((through z v hv).2.2 t).mp (good v ((img.exact v).mpr ⟨z,hv⟩))
      · intro good v hv
        obtain ⟨z,hz⟩ := (img.exact v).mp hv
        exact ((through z v hz).2.2 t).mpr (good z (toChild z (graph.argument_of_value hz)))

end SlotMappedTypedReadback
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.SlotMappedTypedReadback.local_sound
