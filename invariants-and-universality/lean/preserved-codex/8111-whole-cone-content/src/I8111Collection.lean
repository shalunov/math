import I8111Hierarchy

/-! Least containing levels and the Scott trick for a definable class of possible successors. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Internal
universe u
variable {M : Model.{u}}
open Classical
open Reach (ordinalD succ_ord succ_mem below cmp zero_ord)
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R : M.obj → M.obj → Prop} {φ : M.obj → M.obj}
variable {δ ε : M.obj}


def minimal (M : Model.{u}) (R : M.obj → M.obj → Prop) (x δ : M.obj) :=
  M.Ordinal δ ∧ R x δ ∧ ∀ ε, M.mem ε δ → ¬R x ε

def index (M : Model.{u}) (R : M.obj → M.obj → Prop) (x : M.obj) :=
  pick M.empty (minimal M R x)

theorem indexD (d : RelationD M R) (a : V C u) : V C (fun i => index M R (u i)) := by
  apply V.pick (r:=fun i => minimal M R (u i)) (V.const _)
  apply D.and (ordinalD (V.last _))
  apply D.and (d a.up (V.last _))
  apply D.all
  exact ((V.last C.up).mem (V.last C).up).imp (d a.up.up (V.last _)).neg

theorem index_min (d : RelationD M R) (m : ∃ δ, M.Ordinal δ ∧ R x δ) :
    minimal M R x (index M R x) := by
  obtain ⟨a,o,t⟩ := m
  obtain ⟨S,s⟩ := sep (M.succ a) (d (V.const x) (V.root M))
  have l := (s a).mpr ⟨(succ_mem a a).mpr (.inl rfl),t⟩
  obtain ⟨b,u,k⟩ := M.foundation S (fun e => M.empty_spec a (e ▸ l))
  obtain ⟨j,h⟩ := (s b).mp u
  have r := succ_ord o
  have f : minimal M R x b :=
    ⟨below r j,h,fun _ m v => k _ m ((s _).mpr ⟨r.1 _ j _ m,v⟩)⟩
  have unique (c) (g : minimal M R x c) : c = b := by
    rcases cmp g.1 f.1 with e|e|e
    · exact e
    · exact (f.2.2 _ e g.2.1).elim
    exact (g.2.2 _ e h).elim
  rw [index,pick_spec f unique]
  exact f

def contains (M : Model.{u}) (x δ : M.obj) := M.mem x (cumulative M δ)
theorem containsD (M : Model.{u}) : RelationD M (contains M) := fun a b => a.mem (cumulativeD b)

theorem contained (M : Model.{u}) (x : M.obj) : ∃ δ, M.Ordinal δ ∧ contains M x δ := by
  apply induction (P:=fun x => ∃ δ, M.Ordinal δ ∧ contains M x δ) _ _ x
  · apply D.ex
    exact (ordinalD (V.last _)).and (containsD M (V.root M).up (V.last _))
  intro a ih
  let r := index M (contains M)
  have v : V (base M) r := indexD (containsD M) (V.root M)
  obtain ⟨S,t⟩ := replace a (f:=fun y => M.succ (r y)) (v.pair (v.pair v)).su
  have h (y) (m : M.mem y a) : M.Ordinal (r y) ∧ M.mem y (cumulative M (r y)) :=
    let e := index_min (containsD M) (ih _ m)
    ⟨e.1,e.2.1⟩
  have each (b) (w : M.mem b S) : M.Ordinal b := by
    obtain ⟨y,u,rfl⟩ := (t b).mp w
    exact succ_ord (h _ u).1
  have o : M.Ordinal (M.sUnion S) := Brief824.Relative.sup_ord (Packed.ambient_zf M) (S:=S) each
  refine ⟨_,succ_ord o,(cumulative_iff (succ_ord o) _).mpr ⟨_,(succ_mem _ _).mpr (.inl rfl),?_⟩⟩
  intro y u
  have e : M.mem (r y) (M.sUnion S) :=
    (M.union_spec _ _).mpr ⟨_,(t _).mpr ⟨y,u,rfl⟩,(succ_mem _ _).mpr (.inl rfl)⟩
  exact cumulative_mono o e _ (h _ u).2

def pool (M : Model.{u}) (R : M.obj → M.obj → Prop) (x : M.obj) :=
  cumulative M (index M (fun x δ => ∃ y, contains M y δ ∧ R x y) x)

theorem pool_test (d : RelationD M R) :
    RelationD M (fun x δ => ∃ y, contains M y δ ∧ R x y) := by
  intro Γ C u v a b
  apply D.ex
  exact (containsD M (V.last _) b.up).and (d a.up (V.last _))

theorem poolD (d : RelationD M R) : FunctionD M (pool M R) :=
  fun a => cumulativeD (indexD (pool_test d) a)

theorem pooled (d : RelationD M R) (t : ∃ y, R x y) :
    ∃ y, M.mem y (pool M R x) ∧ R x y := by
  obtain ⟨y,h⟩ := t
  obtain ⟨δ,o,j⟩ := contained M y
  exact (index_min (R:=fun x δ => ∃ y, contains M y δ ∧ R x y) (x:=x) (pool_test d) ⟨δ,o,y,j,h⟩).2.1

end IU8111DC.TreeGame.Challenge.Internal
