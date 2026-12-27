import TableOpen824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
open IU16410
namespace Brief824.Principal
open Indexed UnionCode
universe u
variable {M : Sets.{u}} (h : ZF M)
def extra (L : Lists M) : Lists M where
  X := taggedRow h (zero h) L.X
  Y := fun i k => i = pair h (one h) k
  pos := liftEdge h (zero h) (zero h) L.pos
  neg := liftEdge h (zero h) (zero h) L.neg
  out := Eq

theorem valid_extra {L : Lists M} (l : valid L) : valid (extra h L) := by
  refine ⟨?_,fun i => ⟨i,rfl,fun _ e => Eq.symm e⟩⟩
  intro S s ne
  obtain ⟨V,v,e⟩ := sectionIn h (zero h) S
  by_cases u : V ≠ M.empty
  · obtain ⟨i,iv,t⟩ := l.1 V v u
    refine ⟨_,(e _).mp iv,?_⟩
    intro j sj d
    obtain ⟨b,k,rfl⟩ := decompose h j
    simp only [deps,extra,lift_iff,true_and] at d
    rcases d with ⟨rfl,d⟩|⟨rfl,d⟩
    · exact t k ((e _).mpr sj) (.inl d)
    · exact t k ((e _).mpr sj) (.inr d)
  · obtain ⟨i,si⟩ := h.inhabited_of_ne ne
    refine ⟨⟨i,s _ si⟩,si,?_⟩
    rintro j t (⟨_,_,k,rfl,_⟩|⟨_,_,k,rfl,_⟩) <;> exact u (h.ne_empty ((e _).mpr t))

theorem old_row {L : Lists M} {x y V : M.obj} (a : solves (extra h L) x y V)
    (un : ∀ i j, ¬ L.Y i j) (i : O M) :
    Holds M V (pair h (zero h) i) ↔ clause L x M.empty (fun j => Holds M V (pair h (zero h) j)) i := by
  have ne := (numbers h).1
  have route : ∀ (P : Wire M) (A : O M → Prop),
      (∃ j, liftEdge h (zero h) (zero h) P (pair h (zero h) i) j ∧ A j) ↔
      ∃ j, P i j ∧ A (pair h (zero h) j) := by
    intro P A
    constructor
    · rintro ⟨j,⟨k,e,m,rfl,p⟩,v⟩
      rw [(pair_eq h).mp e |>.2]
      exact ⟨_,p,v⟩
    · exact fun ⟨j,p,v⟩ => ⟨_,⟨_,rfl,_,rfl,p⟩,v⟩
  rw [a.2]
  simp only [clause,extra,taggedRow_iff,pair_eq,ne,un,false_and,exists_false,false_or,
    true_and,route]

theorem new_row {L : Lists M} {x y V : M.obj} (a : solves (extra h L) x y V)
    (i : O M) : Holds M V (pair h (one h) i) ↔ onBit M y i := by
  rw [a.2]
  have ne := (numbers h).1
  simp only [clause,extra,taggedRow_iff,pair_eq,true_and]
  constructor
  · rintro (⟨k,⟨e,_⟩,_⟩|⟨k,rfl,v⟩|⟨_,⟨k,e,_⟩,_⟩|⟨_,⟨k,e,_⟩,_⟩)
    · exact False.elim (ne e.symm)
    · exact v
    · exact False.elim (ne ((pair_eq h).mp e).1.symm)
    · exact False.elim (ne ((pair_eq h).mp e).1.symm)
  · exact fun t => .inr (.inl ⟨_,rfl,t⟩)

theorem add_input {f : M.obj} (mf : Word.allBasic h f) :
    ∃ p, code M p ∧ ∃ R : Wire M, RelIn M R ∧ functional R ∧
      ∀ x y, real M x → real M y →
        (∀ i k, R i k → (eval M p x y k.val ↔ Word.cylinder h (M.app f x) i)) ∧
        (∀ i, eval M p x y (pair h (one h) i).val ↔ onBit M y i) := by
  obtain ⟨_,q,uq,b⟩ := mf
  obtain ⟨sx,_,sp,sn,so⟩ := stored_decode h uq.1.1.1
  let L := decode h q
  have s : stored (extra h L) :=
    ⟨tag h _ sx,Indexed.flip h (in_graph h _),tagged h _ _ sp,tagged h _ _ sn,diag h⟩
  obtain ⟨p,cp,r⟩ := compile h s (valid_extra h uq.1.1.2)
  let R := fun i k => ∃ j, k = pair h (zero h) j ∧ L.out i j
  refine ⟨p,cp,R,Indexed.flip h (tag h _ (Indexed.flip h so)),?_,?_⟩
  · intro i
    obtain ⟨k,o,z⟩ := uq.1.1.2.2 i
    refine ⟨_,⟨k,rfl,o⟩,?_⟩
    rintro _ ⟨j,rfl,t⟩
    rw [z j t]
  intro x y rx ry
  obtain ⟨⟨V,a,u⟩,e⟩ := r x y rx ry
  have g : ∀ i : O M, eval M p x y i.val ↔ Holds M V i := by
    intro i
    rw [← e]
    constructor
    · rintro ⟨A,t,j,ij,aj⟩
      change i = j at ij
      rw [u _ t,← ij] at aj
      exact aj
    · exact fun z => ⟨V,a,_,rfl,z⟩
  refine ⟨?_,fun i => (g _).trans (new_row h a i)⟩
  rintro i _ ⟨j,rfl,o⟩
  obtain ⟨U,sub,c⟩ := sectionIn h (zero h) V
  have eq : Holds M U = (fun j => Holds M V (pair h (zero h) j)) := funext fun j => propext (c j)
  have d : solves L x M.empty U := by
    refine ⟨sub,?_⟩
    rw [eq]
    exact old_row h a uq.2
  rw [g,← b _ rx]
  refine (c j).symm.trans ?_
  constructor
  · exact fun t => ⟨U,d,j,o,t⟩
  · rintro ⟨Z,z,k,t,v⟩
    obtain ⟨l,_,l'⟩ := uq.1.1.2.2 i
    rw [UnionCode.unique h uq.1.1.2 z d,(l' k t).trans (l' j o).symm] at v
    exact v
end Brief824.Principal
