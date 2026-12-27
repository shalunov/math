import IU332Pools
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

def Enum (M : Model.{u}) (p F : M.obj) :=
  On M M.omega p ∧ ∀ y, M.mem y F ↔ ∃ n : N M, read M p n.v = y
/-- Unordered subsets admitting a listing and containing an omega-sequence
of distinct members, with both maps inside the model. -/
def Unordered (M : Model.{u}) (Y F : M.obj) :=
  M.sub F Y ∧ (∃ p, Enum M p F) ∧ ∃ j, Emb M M.omega F j
def Families (M : Model.{u}) (Y : M.obj) :=
  cut M (M.power Y) (Unordered M Y)

theorem memFam (Y F : M.obj) : M.mem F (Families M Y) ↔ Unordered M Y F := by
  unfold Families
  rw [mem_cut _ (by unfold Unordered Enum Emb; adfo),M.power_spec]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

def vertex (a : M.obj) (n i : N M) := read M a (chain n i)
def rows (M : Model.{u}) (Y a r : M.obj) := cut M Y fun x =>
  ∃ n i : N M, i < width r n ∧ vertex a n i = x

variable {Γ : Type u} {A : Ctx M Γ} {a b c : Γ → M.obj} {d e : Γ → N M}
theorem vVert (p : V A a) (q : Num A d) (s : Num A e) :
    V A fun t => vertex (a t) (d t) (e t) := p.rd (vChain q s)
theorem nWidth (p : V A a) (q : Num A d) : Num A fun t => width (a t) (d t) := by
  unfold width ev; adfo
macro "rowstep" : tactic => `(tactic| first
  | with_reducible apply vVert
  | with_reducible apply nWidth | with_reducible apply vColor | layerstep)
macro "rowfo" : tactic => `(tactic| repeat' rowstep)
theorem vRows (p : V A a) (q : V A b) (s : V A c) :
    V A fun t => rows M (a t) (b t) (c t) := by
  unfold rows; rowfo

variable {Y h g a r F : M.obj} {n i m j : N M}
theorem vx (n i : N M) : M.mem (chain n i) (XS M) := (memXS _ _).mpr (chain_X n i)
theorem vert_inj (p : Induced M Y h g a) (eq : vertex a n i = vertex a m j) :
    n = m ∧ i = j :=
  chain_inj (p.1.2.1 _ _ (vx _ _) (vx _ _) eq)
theorem vert_edge (p : Induced M Y h g a) :
    Edge M h (vertex a n i) (vertex a m j) ↔ n = m ∧ i ≠ j :=
  (p.2.2 _ _ (chain_X n i) (chain_X m j)).trans comparable
theorem memRows (p : Induced M Y h g a) (r w : M.obj) :
    M.mem w (rows M Y a r) ↔ ∃ n i : N M, i < width r n ∧ vertex a n i = w := by
  unfold rows
  rw [mem_cut _ (by rowfo)]
  exact ⟨And.right,fun k => ⟨by obtain ⟨_,_,_,rfl⟩ := k; exact p.1.2.2 _ (vx _ _),k⟩⟩
theorem hit (p : Induced M Y h g a) (ik : i < width r n) :
    M.mem (vertex a n i) (rows M Y a r) := (memRows p _ _).mpr ⟨_,_,ik,rfl⟩
theorem inside (p : Induced M Y h g a) (r : M.obj) :
    ∀ x, M.mem x (rows M Y a r) → ∃ s, X M s ∧ read M g s = x := by
  intro x hx
  obtain ⟨n,i,_,rfl⟩ := (memRows p _ _).mp hx
  obtain ⟨t,ht,eq⟩ := p.2.1 _ (chain_X n i)
  exact ⟨t,ht,eq.symm⟩

def atIx (r : M.obj) (u : N M) := if hi u < width r (lo u) then hi u else 0
theorem ix_lt (r : M.obj) (u : N M) : atIx r u < width r (lo u) := by
  unfold atIx; split
  · assumption
  · exact width_pos _ _
theorem ix_eq (k : i < width r n) : atIx r (cp n i) = i := by
  unfold atIx
  rw [lo_cp,hi_cp,ite_eq_left k]

theorem unordered_rows (p : Induced M Y h g a) (r : M.obj) :
    Unordered M Y (rows M Y a r) := by
  obtain ⟨f,of',ef⟩ := map_exists M.omega
    (f:=fun z => vertex a (lo (asN M z)) (atIx r (asN M z))) (by unfold atIx; rowfo)
  obtain ⟨q,oq,eq⟩ := map_exists M.omega
    (f:=fun z => vertex a (asN M z) 0) (by rowfo)
  refine ⟨?_,⟨f,of',fun x => ?_⟩,q,oq,?_,?_⟩
  · intro x hx
    obtain ⟨n,i,_,rfl⟩ := (memRows p _ _).mp hx
    exact p.1.2.2 _ (vx n i)
  · rw [memRows p]
    constructor
    · rintro ⟨n,i,k,rfl⟩
      exact ⟨cp n i,by rw [ef _ (cp n i).ok,asN_v,lo_cp,ix_eq k]⟩
    · rintro ⟨n,rfl⟩
      rw [ef _ n.ok,asN_v]
      exact ⟨_,_,ix_lt _ _,rfl⟩
  · intro x y hx hy e
    rw [eq x hx,eq y hy] at e
    have d := (vert_inj p e).1
    have k : (⟨x,hx⟩ : N M) = ⟨y,hy⟩ := by
      rw [← asN_v (⟨x,hx⟩ : N M),← asN_v (⟨y,hy⟩ : N M)]
      exact d
    exact congrArg N.v k
  · intro z hz
    rw [eq _ hz]
    exact hit p (width_pos _ _)

end IU332AD
