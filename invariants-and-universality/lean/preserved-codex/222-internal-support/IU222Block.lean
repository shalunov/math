import IU222Prune
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I F a H b r d : M.obj}

def Candidate (M : Model.{u}) (I a H F b d : M.obj) :=
  (∃ x : Real M, degree x = d) ∧ Conditional M I F (diff M I F) a H b d ∧
    ∀ i, M.mem i F → ∃ y : Real M, degree y = read M b i ∧ Cone M y d

def rawBlock (M : Model.{u}) (I a H F b : M.obj) :=
  pick M.empty (fun C => ∀ d, M.mem d C ↔ Candidate M I a H F b d)

def block (M : Model.{u}) (I a H F b : M.obj) :=
  if FiniteIn M (rawBlock M I a H F b) then rawBlock M I a H F b else M.empty

theorem d_candidate {i a h f b z : Γ → M.obj} (p : V A i) (q : V A a) (u : V A h)
    (v : V A f) (w : V A b) (k : V A z) :
    D A (fun t => Candidate M (i t) (a t) (h t) (f t) (b t) (z t)) := by
  unfold Candidate; fl222

theorem d_raw {i a h f b : Γ → M.obj} (p : V A i) (q : V A a) (u : V A h)
    (v : V A f) (w : V A b) :
    V A (fun t => rawBlock M (i t) (a t) (h t) (f t) (b t)) := by
  apply V.pick (r:=fun t C => ∀ d, M.mem d C ↔ Candidate M (i t) (a t) (h t) (f t) (b t) d)
    (V.const _)
  repeat' first | with_reducible apply d_candidate | fo1

theorem d_block {i a h f b : Γ → M.obj} (p : V A i) (q : V A a) (u : V A h)
    (v : V A f) (w : V A b) :
    V A (fun t => block M (i t) (a t) (h t) (f t) (b t)) :=
  V.ite (d_finite (d_raw p q u v w)) (d_raw p q u v w) (V.const _)

theorem raw_spec (M : Model.{u}) (I a H F b d : M.obj) :
    M.mem d (rawBlock M I a H F b) ↔ Candidate M I a H F b d := by
  obtain ⟨C,h⟩ := sep (degreeSpace M) (p:=Candidate M I a H F b)
    (by apply d_candidate <;> fo)
  have e : ∀ z, M.mem z C ↔ Candidate M I a H F b z := by
    intro z
    refine (h z).trans ⟨And.right,fun hz => ⟨?_,hz⟩⟩
    obtain ⟨x,rfl⟩ := hz.1
    exact degree_bound _
  rw [rawBlock,pick_spec e (fun _ u => M.ext _ _ fun z => (u z).trans (e z).symm)]
  exact e d

theorem block_total (M : Model.{u}) (I a H F b : M.obj) :
    FiniteIn M (block M I a H F b) ∧ DegreeSet M (block M I a H F b) := by
  unfold block
  split
  next h => exact ⟨h,fun _ hz => ((raw_spec _ _ _ _ _ _ _).mp hz).1⟩
  next => exact ⟨empty_fin _,fun _ hz => (M.empty_spec _ hz).elim⟩

theorem candidate_exact (g : Good M I a H r) (f : Head M I F)
    (v : Candidate M I a H F (draw M F a r) d) :
    M.mem d (Output M I a H r) ∧ Exact M I F a r d := by
  obtain ⟨⟨x,rfl⟩,l,e⟩ := v
  refine ⟨(g.2.2 F f).1 x l,fun i => ⟨fun hi => ⟨f.1 i hi,?_⟩,
    fun hi => ((g.2.2 F f).2 i hi.1).1 x l hi.2⟩⟩
  obtain ⟨y,hy,w,hw,le⟩ := e i hi
  rw [array_read (drawn _ _ _ _) hi] at hy
  exact ⟨w,hw,((degree_eq _ _).mp hy).2.trans le⟩

def value (M : Model.{u}) (I a H F r : M.obj) :=
  block M I a H F (draw M F a r)

theorem read_block (h : FiniteOutput M I H) (g : Good M I a H r) (f : Head M I F) (d : M.obj) :
    M.mem d (value M I a H F r) ↔ M.mem d (Output M I a H r) ∧ Exact M I F a r d := by
  have sub : M.sub (rawBlock M I a H F (draw M F a r)) (Output M I a H r) :=
    fun _ hd => (candidate_exact g f ((raw_spec _ _ _ _ _ _ _).mp hd)).1
  have b := fin_sub (h _ (draw_degrees _ _ _ _)).1 sub
  rw [value,block,ite_eq_left b,raw_spec]
  refine ⟨candidate_exact g f,?_⟩
  rintro ⟨hd,e⟩
  obtain ⟨x,rfl⟩ := (h _ (draw_degrees _ _ _ _)).2 d hd
  obtain ⟨G,_,l,w⟩ := prune g x hd
  obtain rfl := exact_unique w e
  exact ⟨⟨x,rfl⟩,l,fun i hi => ⟨_,(array_read (drawn _ _ _ _) hi).symm,((e i).mp hi).2⟩⟩

/-- A set containing every function graph from F into the degrees. -/
def tupleBound (M : Model.{u}) (F : M.obj) :=
  M.power (M.power (M.power (M.sUnion (M.pair F (degreeSpace M)))))

theorem tuple_bound (z : DegreesAt M F b) : M.mem b (tupleBound M F) := by
  apply (M.power_spec _ _).mpr
  intro y hy
  obtain ⟨j,hj,rfl⟩ := (z.1 _).mp hy
  obtain ⟨x,hx⟩ := z.2 j hj
  let B := M.sUnion (M.pair F (degreeSpace M))
  have hj' : M.mem j B := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),hj⟩
  have hv : M.mem (read M b j) B := (M.union_spec _ _).mpr
    ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),hx ▸ degree_bound x⟩
  apply (M.power_spec _ _).mpr
  intro w hw
  apply (M.power_spec _ _).mpr
  intro p hp
  rcases (M.pair_spec _ _ _).mp hw with rfl|rfl
  · rcases (M.pair_spec _ _ _).mp hp with rfl|rfl <;> exact hj'
  · rcases (M.pair_spec _ _ _).mp hp with rfl|rfl
    · exact hj'
    · exact hv

theorem d_power {f : Γ → M.obj} (p : V A f) : V A (fun t => M.power (f t)) := by
  apply V.spec (r:=fun t b => ∀ z, M.mem z b ↔ M.sub z (f t))
  · unfold Sets.sub; fo
  · intro t b
    exact ⟨fun e => M.ext _ _ fun z => (e z).trans (M.power_spec _ _).symm,
      by rintro rfl; exact M.power_spec _⟩

def blockMap (M : Model.{u}) (I a H F : M.obj) :=
  array M (tupleBound M F) (block M I a H F)

theorem map_apply (h : DegreesAt M F b) (I a H : M.obj) :
    read M (blockMap M I a H F) b = block M I a H F b :=
  array_read (array_spec (by apply d_block <;> fo)) (tuple_bound h)

theorem map_total (M : Model.{u}) (I a H F : M.obj) :
    FiniteOutput M F (blockMap M I a H F) := by
  intro b h
  rw [map_apply h]
  exact block_total _ _ _ _ _ _

theorem d_blockMap {i a h f : Γ → M.obj} (p : V A i) (q : V A a) (u : V A h) (v : V A f) :
    V A (fun t => blockMap M (i t) (a t) (h t) (f t)) := by
  apply V.pick (r:=fun t => ArrayOf M (tupleBound M (f t)) (block M (i t) (a t) (h t) (f t)))
    (V.const _)
  unfold ArrayOf tupleBound
  repeat' first | with_reducible apply d_power | with_reducible apply d_block | fo1

end IU222FO
