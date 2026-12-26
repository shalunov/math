import IU311Category
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

/-- Roles in a mixed marking may be assigned to different slots and
different columns on each side. All four objects are internal. -/
def Locations (M : Model.{u}) (q a d f : M.obj) :=
  Small M a ∧ M.sub a q ∧ On M a f ∧ Injects M a f ∧ ∀ i, M.mem i a → M.mem (read M f i) d

def place (M : Model.{u}) (d a f p : M.obj) :=
  cut M (PairBound M d (Cantor M)) fun z =>
    ∃ i, M.mem i a ∧ z = M.ordered (read M f i) (read M p i)

def fixSlots (M : Model.{u}) (a p : M.obj) := tab M a (read M p)

variable {Γ : Type u} {A : Ctx M Γ} {a b c e : Γ → M.obj}
theorem vPlace (ha : V A a) (hb : V A b) (hc : V A c) (he : V A e) :
    V A (fun t => place M (a t) (b t) (c t) (e t)) := by
  unfold place PairBound plusSet
  board311
theorem vFix (ha : V A a) (hb : V A b) :
    V A (fun t => fixSlots M (a t) (b t)) :=
  vTab ha (hb.up.rd (V.last _))

variable {q a₀ d f p r : M.obj}

theorem place_iff (hf : Locations M q a₀ d f) (hp : ArrayOn M q p) (z : M.obj) :
    M.mem z (place M d a₀ f p) ↔ ∃ i, M.mem i a₀ ∧
      z = M.ordered (read M f i) (read M p i) := by
  rw [place,mem_cut _ (by board311)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨i,hi,rfl⟩ := h
  exact pair_mem (hf.2.2.2.2 i hi) (hp.2 i (hf.2.1 i hi))

theorem read_on {d f i z : M.obj} (h : On M d f) (he : M.atPair f i z) : read M f i = z := by
  obtain ⟨j,_,hj⟩ := (h _).mp he
  obtain ⟨rfl,hz⟩ := op_inj hj
  exact hz.symm

theorem agrees_fixed (_ha : M.sub a₀ q) (h : Fits M q (fixSlots M a₀ p) r)
    (i : M.obj) (hi : M.mem i a₀) : read M r i = read M p i := by
  have ht := tab_spec a₀ (f:=read M p) (by obj311)
  exact read_on h.1.1 (h.2 _ ((ht.1 _).mpr ⟨i,hi,by rw [ht.2 i hi]⟩))

theorem place_fixed (hf : Locations M q a₀ d f) (hp : ArrayOn M q p)
    (h : Fits M q (fixSlots M a₀ p) r) :
    place M d a₀ f r = place M d a₀ f p := by
  apply M.ext
  intro z
  rw [place_iff hf hp,place_iff hf h.1]
  exact exists_congr fun i => and_congr_right fun hi => by rw [agrees_fixed hf.2.1 h i hi]

def role (M : Model.{u}) (a f p z : M.obj) :=
  pick M.empty fun i => M.mem i a ∧ z = M.ordered (read M f i) (read M p i)

theorem placed_role (hf : Locations M q a₀ d f) (p i : M.obj) (hi : M.mem i a₀) :
    role M a₀ f p (M.ordered (read M f i) (read M p i)) = i :=
  pick_spec ⟨hi,rfl⟩ fun _ hj => hf.2.2.2.1 _ _ hj.1 hi (op_inj hj.2).1.symm

theorem small_place (hf : Locations M q a₀ d f) (hp : ArrayOn M q p) :
    Small M (place M d a₀ f p) := by
  obtain ⟨n,k,_,hi,hk⟩ := hf.1
  let u := place M d a₀ f p
  obtain ⟨g,hg,he⟩ := map_exists u (f:=fun z => read M k (role M a₀ f p z))
    (by apply V.rd (V.const _); unfold role; apply V.pick <;> board311)
  refine ⟨n,g,hg,?_,?_⟩
  · intro x y hx hy eq
    rw [he x hx,he y hy] at eq
    obtain ⟨i,hi',rfl⟩ := (place_iff hf hp x).mp hx
    obtain ⟨j,hj,rfl⟩ := (place_iff hf hp y).mp hy
    rw [placed_role hf p i hi',placed_role hf p j hj] at eq
    rw [hi _ _ hi' hj eq]
  · intro x hx
    rw [he x hx]
    obtain ⟨i,hi',rfl⟩ := (place_iff hf hp x).mp hx
    rw [placed_role hf p i hi']
    exact hk i hi'

theorem marked_place (hf : Locations M q a₀ d f) (hp : ArrayOn M q p) :
    Mark M d (place M d a₀ f p) := by
  let R := fun j i => M.mem i a₀ ∧ read M f i = j
  let fill := fun j => if ∃ i, R j i then read M p (pick M.empty (R j)) else M.empty
  obtain ⟨x,hx,he⟩ := map_exists d (f:=fill)
    (by unfold fill R; apply V.ite <;> repeat' first | with_reducible apply V.pick | sBoard)
  have put (i) (hi : M.mem i a₀) : read M x (read M f i) = read M p i := by
    have e : pick M.empty (R (read M f i)) = i :=
      pick_spec ⟨hi,rfl⟩ fun j hj => hf.2.2.2.1 _ _ hj.1 hi hj.2
    rw [he _ (hf.2.2.2.2 _ hi)]
    unfold fill
    rw [ite_eq_left (show ∃ k, R (read M f i) k from ⟨i,hi,rfl⟩),e]
  refine ⟨small_place hf hp,x,⟨hx,?_⟩,?_⟩
  · intro j hj
    by_cases h : ∃ i, R j i
    · obtain ⟨i,hi,rfl⟩ := h
      rw [put i hi]
      exact hp.2 i (hf.2.1 i hi)
    · rw [he _ hj]
      unfold fill
      rw [ite_eq_right h]
      exact (M.power_spec _ _).mpr (empty_sub _)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := (place_iff hf hp z).mp hz
    exact (hx _).mpr ⟨_,hf.2.2.2.2 _ hi,by rw [put i hi]⟩

end IU311Internal
