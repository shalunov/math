import P223Meet
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

theorem known_empty (x : Real M) (I a Y r : M.obj) :
    Known M I a Y x ↔ May M I M.empty a Y r x := by
  refine ⟨fun k => ?_,may_empty⟩
  have e : diff M I M.empty = I := M.ext _ _ fun z => by
    rw [diff_spec,and_iff_left (fun t => M.empty_spec _ t)]
  unfold May
  rw [e]
  apply posImp k
  intro t ht b
  have v : splice M I M.empty r t = t := by
    apply rows_eq (spliced _ _ _ _ _) ht
    intro i hi
    rw [splice_at hi,ite_eq_right (M.empty_spec _)]
  rwa [v]

def LowerHead (M : Model.{u}) (I J a H r : M.obj) (x : Real M) (F : M.obj) :=
  Head M I F ∧ ∀ k, M.mem k J → ∀ G, Head M I G →
    May M I G a (read M H k) r x → M.sub F G

/-- Any list that contains x conditionally has the same unique least head.
The minimum is taken over the model's own natural numbers. -/
theorem minimum (h : Coherent M I J a H r) (hj : M.mem j J)
    (f : Head M I F) (b : May M I F a (read M H j) r x) :
    ∃ K, LowerHead M I J a H r x K ∧ May M I K a (read M H j) r x := by
  let P := fun n => ∃ K, Head M I K ∧ May M I K a (read M H j) r x ∧ card M K = n
  have d : D (base M) (fun t => P (asN M t)) := by
    unfold P
    repeat' first | with_reducible apply d_card | cp223step
  obtain ⟨_,⟨K,u,v,rfl⟩,l⟩ := least (P:=P) d ⟨_,F,f,b,rfl⟩
  refine ⟨K,⟨u,?_⟩,v⟩
  intro k hk G g m i hi
  apply byContradiction
  intro n
  have e := h j hj k hk K u G g i hi n x m v
  have w := head_erase u i
  have s : M.sub (erase M K i) K := fun _ t => ((erase_spec _ _ _ _).mp t).1
  have eq := same_size_sub w.2 u.2
    ((card_mono u.2 s).resolve_right (fun y => l _ y ⟨_,w,e,rfl⟩)) s
  exact ((erase_spec _ _ _ _).mp (show M.mem i (erase M K i) by rwa [eq])).2 rfl

theorem constant_iff (l : LowerHead M I J a H r x F)
    (hj : M.mem j J) (p : May M I F a (read M H j) r x) :
    C M I a (read M H j) (degree x) ↔ F = M.empty := by
  rw [C_degree]
  refine ⟨fun b => ?_,fun e => may_empty (e ▸ p)⟩
  have u := l.2 _ hj _ ⟨fun _ v => (M.empty_spec _ v).elim,empty_fin _⟩
    ((known_empty x _ _ _ r).mp b)
  exact M.ext _ _ fun _ => ⟨u _,fun v => (M.empty_spec _ v).elim⟩

def ListsAt (M : Model.{u}) (I J a H S₀ r : M.obj) :=
  ∀ x : Real M, (∃ j, M.mem j J ∧ Cone M x (Output M I a (read M H j) r)) →
    ∃ F, LowerHead M I J a H r x F ∧ ∀ k, M.mem k J →
      Cone M x (Output M I a (read M H k) r) →
        M.sub F (read M S₀ k) ∧ May M I F a (read M H k) r x ∧
          (C M I a (read M H k) (degree x) ↔ F = M.empty)

theorem lower_lists (h : Coherent M I J a H r) (s : Factors M I J a H S₀)
    (z : ∀ j, M.mem j J → SliceAt M I J a H S₀ j r) :
    ListsAt M I J a H S₀ r := by
  rintro x ⟨j,hj,b⟩
  obtain ⟨F,l,v⟩ := minimum h hj (s.2 _ hj).1.1 ((z _ hj).1 x b)
  refine ⟨F,l,?_⟩
  intro k hk m
  have p := (z _ hk).1 _ m
  have g := (s.2 _ hk).1.1
  obtain ⟨G,w,q⟩ := minimum h hk g p
  have e : G = F := M.ext _ _ fun _ => ⟨w.2 j hj F l.1 v _,l.2 k hk G w.1 q _⟩
  subst G
  exact ⟨l.2 k hk _ g p,q,constant_iff l hk q⟩

/-- No finiteness requirement on U. Every witnessing degree misses every
constant list on U and its own shared head is nonempty. -/
theorem common_head (z : ListsAt M I J a H S₀ r)
    (sub : M.sub U J) (ne : ∃ j, M.mem j U)
    (b : ∀ j, M.mem j U → Lower M (degree x) (Output M I a (read M H j) r))
    (n : ¬ ∀ j, M.mem j U → C M I a (read M H j) (degree x)) :
    ∃ F, LowerHead M I J a H r x F ∧ (∃ i, M.mem i F) ∧
      ∀ k, M.mem k U → M.sub F (read M S₀ k) ∧ ¬C M I a (read M H k) (degree x) := by
  obtain ⟨j,hj⟩ := ne
  obtain ⟨F,h,v⟩ := z x ⟨j,sub _ hj,(lower_degree _ _).mp (b j hj)⟩
  have l (k) (hk : M.mem k U) := v k (sub _ hk) ((lower_degree _ _).mp (b k hk))
  have d : F ≠ M.empty := fun e => n fun k hk => (l k hk).2.2.mpr e
  refine ⟨F,h,?_,fun k hk => ⟨(l k hk).1,fun w => d ((l k hk).2.2.mp w)⟩⟩
  exact byContradiction fun no => d (M.ext _ _ fun i => ⟨fun g => (no ⟨i,g⟩).elim,
    fun g => (M.empty_spec _ g).elim⟩)

theorem common_implies_overlap (z : ListsAt M I J a H S₀ r)
    (sub : M.sub U J) (ne : ∃ j, M.mem j U) :
    Common M I a H U r → Overlap M S₀ U := by
  rintro ⟨_,⟨x,rfl⟩,b,n⟩
  obtain ⟨_,_,⟨i,t⟩,v⟩ := common_head z sub ne b n
  exact ⟨i,fun k hk => (v k hk).1 _ t⟩

end IU223FO.Project
