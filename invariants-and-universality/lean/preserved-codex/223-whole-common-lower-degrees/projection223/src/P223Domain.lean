import P223Anchor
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

theorem hits_typical (ad : AD M) (c : CountableIn M I) (q : CountableIn M J) (a H : M.obj) :
    Typical M I (fun r => ∀ j, M.mem j J → ∀ i, M.mem i I →
      (Hit M I a (read M H j) i ↔ Cone M (X M a r i) (Output M I a (read M H j) r))) := by
  apply simultaneous_of_ad ad c q
  · unfold Hit Positive X Output row; cp223
  intro j _
  apply simultaneous_of_ad ad c c
  · unfold Hit Positive X Output row; cp223
  intro i hi
  by_cases b : Hit M I a (read M H j) i
  · exact (hit_full ad c hi b).imp fun _ _ v => ⟨fun _ => v,fun _ => b⟩
  have u : Typical M I (fun r => ¬Cone M (X M a r i) (Output M I a (read M H j) r)) :=
    not_not.mp (mt pos_iff.mpr b)
  exact u.imp fun _ _ v => ⟨fun k => (b k).elim,fun k => (v k).elim⟩

def Computed (M : Model.{u}) (I J a H S₀ K : M.obj) :=
  ArrayOf M J (read M K) K ∧ ∀ j, M.mem j J →
    Head M I (read M K j) ∧ M.sub (read M K j) (read M S₀ j) ∧
    ∀ i, M.mem i (read M K j) ↔ M.mem i I ∧ Hit M I a (read M H j) i

def ExactAt (M : Model.{u}) (I J a H K r : M.obj) :=
  ∀ j, M.mem j J → Exact M I (read M K j) a r (Output M I a (read M H j) r)

theorem computed_graph (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (s : Factors M I J a H S₀) (b : ComputedInside M I J a H S₀) :
    ∃ K, Computed M I J a H S₀ K ∧ Typical M I (ExactAt M I J a H K) := by
  have t := hits_typical ad c q a H
  obtain ⟨r,_,h,u⟩ := witness c (typical_pair b t)
  let f := fun j => support M I a r (Output M I a (read M H j) r)
  have d : V (base M) f := by
    apply d_support (V.const _) (V.const _) (V.const _)
    unfold Output; cp223
  let A₀ := array M J f
  have p (j) (hj : M.mem j J) (i) :
      M.mem i (read M A₀ j) ↔ M.mem i I ∧ Hit M I a (read M H j) i := by
    rw [array_read (array_spec d) hj]
    exact (support_spec _ _ _ _ _ i).trans (and_congr_right fun hi => (u j hj i hi).symm)
  refine ⟨A₀,⟨canonical d,?_⟩,?_⟩
  · intro j hj
    have l : M.sub (read M A₀ j) (read M S₀ j) := by
      intro i hi
      obtain ⟨m,v⟩ := (p j hj i).mp hi
      exact h j hj i m ((u j hj i m).mp v)
    exact ⟨⟨fun i hi => ((p j hj i).mp hi).1,fin_sub (s.2 _ hj).1.1.2 l⟩,l,p j hj⟩
  exact t.imp fun _ _ v j hj i =>
    (p j hj i).trans (and_congr_right fun hi => v j hj i hi)

def Domain (M : Model.{u}) (I J a H S₀ K r : M.obj) :=
  (∀ j, M.mem j J → SliceAt M I J a H S₀ j r) ∧
  ListsAt M I J a H S₀ r ∧ ExactAt M I J a H K r ∧ Sole M I J a H S₀ r ∧
  ∀ j, M.mem j J → ContainsC M I a (read M H j) r

theorem domain (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Factors M I J a H S₀)
    (k : Typical M I (ExactAt M I J a H K)) : Typical M I (Domain M I J a H S₀ K) := by
  have v := simultaneous_of_ad ad c q (fun j r => ContainsC M I a (read M H j) r)
    (by unfold ContainsC C Positive Lower Output; cp223) (fun _ hj => contains_c ad c (f _ hj) a)
  apply (typical_pair (slice_domain ad c q f s) (typical_pair (coherent ad c q f a)
    (typical_pair k (typical_pair (sole ad c q f s) v)))).imp
  exact fun _ _ t => ⟨t.1,lower_lists t.2.1 s t.1,t.2.2⟩

/-- On a single domain, the very same input degree gives the forward
witness for all subfamilies sharing a computed site. -/
theorem bounds (z : Domain M I J a H S₀ K r)
    (sub : M.sub U J) (ne : ∃ j, M.mem j U) :
    (Overlap M K U → Common M I a H U r) ∧
      (Common M I a H U r → Overlap M S₀ U) := by
  refine ⟨?_,common_implies_overlap z.2.1 sub ne⟩
  rintro ⟨i,u⟩
  obtain ⟨j,hj⟩ := ne
  have b (k) (hk : M.mem k U) := (z.2.2.1 k (sub _ hk) i).mp (u k hk)
  refine ⟨_,⟨X M a r i,rfl⟩,fun k hk => (lower_degree _ _).mpr (b k hk).2,?_⟩
  exact fun v => (z.1 j (sub _ hj)).2.1 i (b j hj).1 ((C_degree _).mp (v j hj))

theorem singleton_iff (f : Family M I J H) (z : Domain M I J a H S₀ K r)
    (hj : M.mem j J) :
    Overlap M S₀ (single M j) ↔ Common M I a H (single M j) r := by
  have t : M.sub (single M j) J := fun _ h => (single_mem.mp h).symm ▸ hj
  refine ⟨?_,common_implies_overlap z.2.1 t ⟨j,single_mem.mpr rfl⟩⟩
  rintro ⟨i,h⟩
  exact singleton_witness z.2.2.2.1 f hj ⟨i,h _ (single_mem.mpr rfl)⟩

end IU223FO.Project
