import IU884InternalMachine

/-! Reassociation of three oracle tapes in arbitrary membership models.
This is an actual register-machine simulation on the internal natural
numbers. The low-order binary address substitution is
00 ↦ 0, 01 ↦ 10, 1 ↦ 11. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column Machine
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section

def forkBit (f g : Index M → Index M) (x : Index M) :=
  if parity x then g (half x) else f (half x)

theorem atBit (f g : Index M → Index M) (b : Bool) (x : Index M) :
    forkBit f g (push b x) = if b then g x else f x := by
  have h := push_inj (rebuild (push b x))
  unfold forkBit
  rw [← h.1,← h.2]

theorem fork_rep {f g : Index M → Index M}
    (a : ∃ r, Represents r f) (b : ∃ r, Represents r g) :
    ∃ r, Represents r (forkBit f g) := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,k⟩ := b
  obtain ⟨p,lo⟩ := push_rep (M:=M) false
  obtain ⟨q,hi⟩ := push_rep (M:=M) true
  let P := fun x y => (∃ i, edge p i x ∧ edge r i y) ∨ (∃ i, edge q i x ∧ edge s i y)
  refine realizeRule _ P (by iu884_formula) ?_
  intro i y
  obtain ⟨b,x,rfl⟩ := Column.split i
  rw [atBit]
  constructor
  · rintro (⟨j,t,u⟩|⟨j,t,u⟩)
    · obtain ⟨rfl,rfl⟩ := prefix_preimage lo t
      exact (h.atEdge x _).mp u
    · obtain ⟨rfl,rfl⟩ := prefix_preimage hi t
      exact (k.atEdge x _).mp u
  · rintro rfl
    cases b
    · exact .inl ⟨_,lo.2 x,h.2 x⟩
    · exact .inr ⟨_,hi.2 x,k.2 x⟩

theorem rep_twice (b c : Bool) :
    ∃ r : M, Represents r (fun x => push b (push c x)) := by
  obtain ⟨p,h⟩ := push_rep (M:=M) b
  obtain ⟨q,k⟩ := push_rep (M:=M) c
  refine realizeRule _ (fun x y => ∃ t, edge q x t ∧ edge p t y) (by iu884_formula) ?_
  intro x y
  constructor
  · rintro ⟨t,l,v⟩
    rw [(k.atEdge x _).mp l] at v
    exact (h.atEdge _ _).mp v
  · rintro rfl
    exact ⟨_,k.2 x,h.2 _⟩

def rightIndex : Index M → Index M :=
  forkBit (forkBit (push false) (fun x => push true (push false x)))
    (fun x => push true (push true x))

def leftIndex : Index M → Index M :=
  forkBit (fun x => push false (push false x))
    (forkBit (fun x => push false (push true x)) (push true))

theorem lr (x : Index M) : leftIndex (rightIndex x) = x := by
  obtain ⟨b,y,rfl⟩ := Column.split x
  obtain ⟨c,z,rfl⟩ := Column.split y
  cases b <;> cases c <;> simp only [rightIndex,leftIndex,atBit,Bool.false_eq_true,
    ite_false,ite_true]

theorem rl (x : Index M) : rightIndex (leftIndex x) = x := by
  obtain ⟨b,y,rfl⟩ := Column.split x
  obtain ⟨c,z,rfl⟩ := Column.split y
  cases b <;> cases c <;> simp only [rightIndex,leftIndex,atBit,Bool.false_eq_true,
    ite_false,ite_true]

theorem fork_comp {i k : M} (e : PairOK i k) {f g : Index M → Index M}
    (a : Comp i k f) (b : Comp i k g) : Comp i k (forkBit f g) := by
  apply by_bit e
  intro d
  cases d
  · simpa only [atBit,Bool.false_eq_true,ite_false] using
      (show Comp i k (fun x => f x) from a)
  · simpa only [atBit,ite_true] using (show Comp i k (fun x => g x) from b)

theorem executable_of_rep {r : M} {f : Index M → Index M} (h : Represents r f)
    (a : ∀ i k, PairOK i k → Comp i k f) : Executable r := by
  intro i j k t v w hv hw
  apply (a i k t.1 v w hv hw).map
  intro p g x y l
  let u : Index M := ⟨x,(h.1.val l).1⟩
  rw [(h.atEdge u y).mp l]
  exact (g u).calc j

theorem assoc_perm (M : Type u) [lang.Structure M] [ZF M] :
    ∃ g f : M, Represents g rightIndex ∧ Bijection g ωₘ ωₘ ∧ Bijection f ωₘ ωₘ ∧
      Inverse g f ∧ Executable g ∧ Executable f := by
  obtain ⟨g,a⟩ : ∃ g : M, Represents g rightIndex :=
    fork_rep (fork_rep (push_rep false) (rep_twice true false)) (rep_twice true true)
  obtain ⟨f,b⟩ : ∃ f : M, Represents f leftIndex :=
    fork_rep (rep_twice false false) (fork_rep (rep_twice false true) (push_rep true))
  have t : Inverse g f := by
    intro x y
    constructor
    · intro l
      let u : Index M := ⟨y,(b.1.val l).1⟩
      rw [(b.atEdge u x).mp l]
      exact (a.atEdge _ _).mpr (congrArg Subtype.val (rl u).symm)
    · intro l
      let u : Index M := ⟨x,(a.1.val l).1⟩
      rw [(a.atEdge u y).mp l]
      exact (b.atEdge _ _).mpr (congrArg Subtype.val (lr u).symm)
  refine ⟨g,f,a,⟨a.1,?_,?_⟩,⟨b.1,?_,?_⟩,t,?_,?_⟩
  · exact fun _ _ _ x y => b.1.2.2 _ _ _ ((t _ _).mpr x) ((t _ _).mpr y)
  · intro y hy
    obtain ⟨x,k⟩ := b.1.2.1 y hy
    exact ⟨x,(t _ _).mp k⟩
  · exact fun _ _ _ x y => a.1.2.2 _ _ _ ((t _ _).mp x) ((t _ _).mp y)
  · intro x hx
    obtain ⟨y,k⟩ := a.1.2.1 x hx
    exact ⟨y,(t _ _).mpr k⟩
  · exact executable_of_rep a fun _ _ e => fork_comp e
      (fork_comp e (push_comp e false) (combine e (push_comp e false) (push_comp e true)))
      (combine e (push_comp e true) (push_comp e true))
  · exact executable_of_rep b fun _ _ e => fork_comp e
      (combine e (push_comp e false) (push_comp e false))
      (fork_comp e (combine e (push_comp e true) (push_comp e false)) (push_comp e true))

variable {b r s br rs X Y g d : M}

theorem read_even (a : Interleave b r X) (i : Index M) :
    (push false i).val ∈ₘ X ↔ i.val ∈ₘ b := (join_read a (low_edge i)).1

theorem read_odd (a : Interleave b r X) (i : Index M) :
    (push true i).val ∈ₘ X ↔ i.val ∈ₘ r := (join_read a (low_edge i)).2

theorem assoc_pull (h : Represents g rightIndex) (a : Interleave b r br)
    (c : Interleave r s rs) (u : Interleave b rs X) (v : Interleave br s Y) :
    Pull g X Y := by
  have w (i : Index M) : i.val ∈ₘ Y ↔ (rightIndex i).val ∈ₘ X := by
    obtain ⟨k,x,rfl⟩ := Column.split i
    cases k
    · obtain ⟨k,y,rfl⟩ := Column.split x
      cases k
      · simp only [rightIndex,atBit,Bool.false_eq_true,ite_false]
        exact ((read_even v _).trans (read_even a _)).trans (read_even u _).symm
      · simp only [rightIndex,atBit,Bool.false_eq_true,ite_false,ite_true]
        exact ((read_even v _).trans (read_odd a _)).trans
          ((read_odd u _).trans (read_even c _)).symm
    · simp only [rightIndex,atBit,ite_true]
      exact (read_odd v _).trans ((read_odd u _).trans (read_odd c _)).symm
  intro i
  constructor
  · intro l
    let j : Index M := ⟨i,v.1 i l⟩
    exact ⟨_,h.2 j,(w j).mp l⟩
  · rintro ⟨n,k,l⟩
    let j : Index M := ⟨i,(h.1.val k).1⟩
    rw [(h.atEdge j _).mp k] at l
    exact (w j).mpr l

theorem assoc_degree (a : Interleave b r br) (c : Interleave r s rs)
    (u : Interleave b rs X) (v : Interleave br s Y) (t : DegreeOf X d) :
    DegreeOf Y d := by
  obtain ⟨g,f,h,hg,hf,e,p,q⟩ := assoc_perm M
  obtain ⟨i,m,n,z,l⟩ := neutral M
  have k := assoc_pull h a c u v
  have w := pull_back hg e u.1 k
  have j : Inverse f g := fun _ _ => (e _ _).symm
  intro Z
  refine (t Z).trans (and_congr_right fun hz => ?_)
  have a' := l _ hz
  exact ⟨fun r' => ⟨computes_translate hf m q p j z w a' r'.1,
    computes_translate m hg z z n p a' k r'.2⟩,
    fun r' => ⟨computes_translate hg m p q e z k a' r'.1,
    computes_translate m hf z z n q a' w r'.2⟩⟩

end
end InvariantsUniversality.Internal884.Q885
