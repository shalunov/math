import IU324Numbers
open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

variable {n w v e u T K Q P i j : M.obj} {m k l r : N M}

/-- An n-set of nonempty subsets of j with all j singleton subsets
mandatory. Removing the singletons gives exactly the extra choices. -/
def choices (M : Model.{u}) (n j : M.obj) :=
  cut M (M.power (parts M j)) fun a =>
    (∀ i, M.mem i j → M.mem (M.singleton i) a) ∧ Size M n a

theorem dchoices (d : V A f) (e : V A h) :
    V A (fun z => choices M (f z) (h z)) := by
  unfold choices Sets.singleton
  repeat' first | with_reducible apply dsize | mstep

theorem choice_iff (n j a : M.obj) : M.mem a (choices M n j) ↔
    M.sub a (parts M j) ∧ (∀ i, M.mem i j → M.mem (M.singleton i) a) ∧ Size M n a := by
  unfold choices
  rw [mem_cut _ (by unfold Sets.singleton; repeat' first | with_reducible apply dsize | mstep),
    M.power_spec]

theorem parts_finite (h : Small M a) : Small M (parts M a) :=
  h.power.down fun _ hx => (M.power_spec _ _).mpr ((parts_iff _ _).mp hx).1

theorem choices_finite (n : M.obj) (k : N M) : Small M (choices M n k.v) :=
  (parts_finite (nsmall k)).power.down fun _ hx =>
    (M.power_spec _ _).mpr ((choice_iff _ _ _).mp hx).1

def singles (M : Model.{u}) (j : M.obj) := img M j M.singleton
theorem singles_iff (j x : M.obj) : M.mem x (singles M j) ↔ ∃ i, M.mem i j ∧ x = M.singleton i :=
  mem_img _ (f:=M.singleton) (by unfold Sets.singleton; ob) _

theorem singles_sub (j : M.obj) : M.sub (singles M j) (parts M j) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := (singles_iff _ _).mp hx
  exact (parts_iff _ _).mpr ⟨fun _ h => ((single _ _).mp h).symm ▸ hi,
    ⟨i,(single _ _).mpr rfl⟩⟩

theorem size_id (a : M.obj) : Size M a a := by
  obtain ⟨f,hf,eq⟩ := IU311Internal.map_exists a (V.root M)
  refine ⟨f,hf,fun x y hx hy h => (eq x hx).symm.trans (h.trans (eq y hy)),?_⟩
  apply M.ext
  intro y
  rw [push_iff]
  exact ⟨fun ⟨x,hx,h⟩ => (h.trans (eq x hx)).symm ▸ hx,fun hy => ⟨y,hy,(eq _ hy).symm⟩⟩

theorem size_singles (j : M.obj) : Size M j (singles M j) := by
  apply number_image (size_id j) (v:=M.singleton) (by unfold Sets.singleton; ob)
  exact fun x y _ _ h => (single _ _).mp ((congrArg (M.mem x) h).mp ((single x x).mpr rfl))

/-- Concrete model set of the additional (n-j)-subsets. The size
constraint uses disjoint addition of exactly j mandatory elements. -/
def extras (M : Model.{u}) (n j : M.obj) :=
  cut M (M.power (diff M (parts M j) (singles M j))) fun b =>
    Size M n (un M (singles M j) b)

theorem extra_iff (n j b : M.obj) : M.mem b (extras M n j) ↔
    M.sub b (diff M (parts M j) (singles M j)) ∧ Size M n (un M (singles M j) b) := by
  rw [extras,mem_cut _ (by repeat' first | with_reducible apply dsize | mstep),M.power_spec]

theorem remove_singles (h : M.mem a (choices M n j)) :
    M.mem (diff M a (singles M j)) (extras M n j) ∧
    un M (singles M j) (diff M a (singles M j)) = a := by
  obtain ⟨s,t,u⟩ := (choice_iff _ _ _).mp h
  have incl : M.sub (singles M j) a := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (singles_iff _ _).mp hx
    exact t _ hi
  have eq : un M (singles M j) (diff M a (singles M j)) = a := by
    apply M.ext
    intro x
    rw [mem_un,diff_iff]
    exact ⟨fun h' => h'.elim (incl _) And.left,fun hx =>
      (Classical.em (M.mem x (singles M j))).imp_right fun no => ⟨hx,no⟩⟩
  exact ⟨(extra_iff _ _ _).mpr ⟨fun x hx => (diff_iff _ _ _).mpr
    (((diff_iff _ _ _).mp hx).imp_left (s x)),by rwa [eq]⟩,eq⟩

theorem insert_singles (h : M.mem b (extras M n j)) :
    M.mem (un M (singles M j) b) (choices M n j) ∧
    diff M (un M (singles M j) b) (singles M j) = b := by
  obtain ⟨s,t⟩ := (extra_iff _ _ _).mp h
  refine ⟨(choice_iff _ _ _).mpr ⟨fun x hx => ((mem_un _ _ _).mp hx).elim
    (singles_sub _ x) (fun u => ((diff_iff _ _ _).mp (s x u)).1),
    fun i hi => (mem_un _ _ _).mpr (.inl ((singles_iff _ _).mpr ⟨_,hi,rfl⟩)),t⟩,?_⟩
  apply M.ext
  intro x
  rw [diff_iff,mem_un]
  exact ⟨fun u => u.1.resolve_left u.2,fun hx => ⟨.inr hx,((diff_iff _ _ _).mp (s _ hx)).2⟩⟩

def Term (M : Model.{u}) (n j r : M.obj) := Size M r (choices M n j)
def Formula (M : Model.{u}) (n r : N M) :=
  (∀ j : N M, 0 < j → j ≤ n → Emb M (choices M n.v j.v) r.v) ∧
    ∃ j : N M, 0 < j ∧ j ≤ n ∧ Term M n.v j.v r.v

theorem max_index (n : M.obj) (k : N M) :
    ∃ j : N M, 0 < j ∧ j ≤ S k ∧
      ∀ i : N M, 0 < i → i ≤ S k → Emb M (choices M n i.v) (choices M n j.v) := by
  apply D.ind (r:=fun t => ∃ j : N M, 0 < j ∧ j ≤ S t ∧
    ∀ i : N M, 0 < i → i ≤ S t → Emb M (choices M n i.v) (choices M n j.v)) _ _ _ k
  · repeat' first | with_reducible apply demb | with_reducible apply dchoices | objstep
  · refine ⟨S 0,next _,refl _,fun i pi li => ?_⟩
    rw [anti li (Sle.mpr pi)]
    exact inclusion (subrefl _)
  intro t ih
  obtain ⟨j,pj,lj,hj⟩ := ih
  let v := S (S t)
  have pv : (0 : N M) < v := llt (zle _) (next _)
  have split' (i : N M) (hi : i ≤ v) : i = v ∨ i ≤ S t := hi.imp_right ltS.mp
  obtain ⟨a,sa⟩ := numbered (choices_finite n j)
  obtain ⟨b,sb⟩ := numbered (choices_finite n v)
  rcases total a b with h|h
  · refine ⟨v,pv,refl _,fun i pi li => ?_⟩
    rcases split' i li with rfl|hi
    · exact inclusion (subrefl _)
    · exact (((hj i pi hi).comp sa.rev.into).comp (inclusion (num_sub h))).comp sb.into
  · refine ⟨j,pj,ll lj (le_of_lt (next _)),fun i pi li => ?_⟩
    rcases split' i li with rfl|hi
    · exact (sb.rev.into.comp (inclusion (num_sub (le_of_lt h)))).comp sa.into
    · exact hj i pi hi

theorem formula_exists (pos : (0 : N M) < m) : ∃ r, Formula M m r := by
  rcases casesN m with h|⟨k,rfl⟩
  · exact (ne_of_lt pos h.symm).elim
  obtain ⟨j,pj,lj,hi⟩ := max_index (S k).v k
  obtain ⟨r,s⟩ := numbered (choices_finite (S k).v j)
  exact ⟨r,fun i pi li => (hi i pi li).comp s.rev.into,j,pj,lj,s⟩

theorem Formula.le (h : Formula M m r)
    (t : ∀ j : N M, 0 < j → j ≤ m → Emb M (choices M m.v j.v) l.v) : r ≤ l := by
  obtain ⟨j,pj,lj,s⟩ := h.2
  exact emb_le ((Size.into s).comp (t j pj lj))

theorem Formula.unique (h : Formula M m r) (t : Formula M m l) : r = l :=
  anti (h.le t.1) (t.le h.1)

end IU324AD
