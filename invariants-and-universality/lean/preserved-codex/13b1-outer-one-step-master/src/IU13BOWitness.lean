import IU13BTGroundTree

/-! The same finite tree for unrestricted witnesses. The ambient statement
does not require either the tapes or the path code to belong to the ground. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}

def Bad (a : Assignment) (v : ℕ → Second) :=
  ∃ L : C → C, Respects L a ∧ ∃ b : Second, ∀ i, ¬ Second.Compatible L b (v i)

def Labelled (a : Assignment) (v : ℕ → Second) (s : Stem) (x y : Vec k) :=
  Function.Injective x ∧ (∀ j u, a.val (x j) = some u → y j = u) ∧
    ∀ i, Reject a s (v i) x y

theorem labelled_iff (en : Lists e a) (tr : Tree a e v T) (s : Stem) (k : ℕ)
    (cv : ∀ i, Dom a (v i)) :
    (∃ w, Branch T s k w) ↔ ∃ x y : Vec k, Labelled a v s x y := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨f,_,p,c⟩ := (branch_iff tr _ _ _).mp h
    have r := diagonal (fun i => (p i).1) c
    exact ⟨dx f,dy f,injective_of_reads (r 0) (p 0).2.1,fixed_labels en p r,
      fun i => (finite_reject (r i) _ _ _ (p i).2.2.2.1).mp (p i).2.2.2.2⟩
  · rintro ⟨x,y,inj,fix,no⟩
    obtain ⟨L,h,u⟩ := complete_labels inj fix
    have bad (i) := (reject_iff h (cv i) s u).mp (no i)
    choose f p r using offer inj en h cv bad
    refine ⟨fun i => (f i).key,(branch_iff tr _ _ _).mpr ⟨f,fun _ => rfl,p,?_⟩⟩
    intro i j l m hi hj
    exact ⟨((r i l).1 m hi).trans ((r j l).1 m hj).symm,
      ((r i l).2 m hi).trans ((r j l).2 m hj).symm⟩

theorem bad_iff_path (en : Lists e a) (tr : Tree a e v T) (cv : ∀ i, Dom a (v i)) :
    Bad a v ↔ ∃ u, Path T u := by
  constructor
  · rintro ⟨L,h,b,w⟩
    obtain ⟨k,x,inj,eq⟩ := present b
    have r : Labelled a v b.s x (L ∘ x) := by
      refine ⟨inj,fun j y l => h _ _ l,fun i => ?_⟩
      rw [reject_iff h (cv i) _ (y := L ∘ x) (fun _ => rfl),eq]
      exact w i
    obtain ⟨z,kz⟩ := (labelled_iff en tr _ _ cv).mpr ⟨_,_,r⟩
    exact ⟨prepend (tag b.s k) z,(path_iff tr _).mpr ⟨_,_,rfl,kz⟩⟩
  · rintro ⟨u,hu⟩
    obtain ⟨s,k,_,b⟩ := (path_iff tr _).mp hu
    obtain ⟨x,y,inj,fix,no⟩ := (labelled_iff en tr s k cv).mp ⟨_,b⟩
    obtain ⟨L,h,l⟩ := complete_labels inj fix
    exact ⟨L,h,candidate s x,fun i => (reject_iff h (cv i) _ l).mp (no i)⟩

theorem countable_tree [Countable ↥g.M] (mt : T ∈ g.M) : Countable ↥T :=
  Function.Injective.countable (f := fun t : ↥T => (⟨t.val,g.P.down mt t.property⟩ : ↥g.M))
    (fun _ _ h => Subtype.ext (congrArg (fun u : ↥g.M => u.val) h))

end IU13B.Outer
