import IUTreeFamily

/-! Tree groups from §5.1. Positive levels are indexed by n+1. Each group is
the finite-support sum of copies of Z/2 at nodes of that level. -/
noncomputable section
open Function Filter Topology
namespace ToralAbC.Symbolic
namespace Branch

abbrev Vector := List ℕ →₀ ZMod 2
def Level (T : Trees) (n : ℕ) (g : Vector) :=
  ∀ u ∈ g.support, u.length = n+1 ∧ T.val u = true

def rho (n : ℕ) (g : Vector) := Finsupp.mapDomain (List.take (n+1)) g
def parity (g : Vector) := g.sum fun _ z => z

theorem rho_add (n : ℕ) (g h : Vector) : rho n (g+h) = rho n g + rho n h :=
  Finsupp.mapDomain_add

theorem rho_single (n : ℕ) (u : List ℕ) :
    rho n (Finsupp.single u 1) = Finsupp.single (u.take (n+1)) 1 :=
  Finsupp.mapDomain_single

theorem rho_comp {n m : ℕ} (hn : n ≤ m) (g : Vector) :
    rho n (rho m g) = rho n g := by
  unfold rho
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun u _ => by simp [List.take_take,hn]

theorem rho_parity (n : ℕ) (g : Vector) : parity (rho n g) = parity g :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem prefix_mem {T : Trees} {u : List ℕ} (h : T.val u = true) (n : ℕ) :
    T.val (u.take n) = true :=
  T.property.1 _ (u.drop n) (by rw [List.take_append_drop];exact h)

theorem rho_level {T : Trees} {g : Vector} {n m : ℕ} (hn : n ≤ m)
    (hg : Level T m g) : Level T n (rho n g) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  have h := hg v hv
  exact ⟨by simp [h.1,hn],prefix_mem h.2 _⟩

/-- A bit history need not be a prefix enumeration. Close the observed positive
nodes under predecessors before forming the finite-stage groups. -/
def seen {N : ℕ} (w : Word Bits N) (n : ℕ) : Finset (List ℕ) :=
  (Finset.univ.filter (fun i : Fin N => w i = true ∧ n+1 ≤ (node i.val).length)).image
    (fun i => (node i.val).take (n+1))

def Visible {N : ℕ} (w : Word Bits N) (n : ℕ) (g : Vector) := g.support ⊆ seen w n

theorem visible_rho {N n m : ℕ} {w : Word Bits N} {g : Vector}
    (hn : n ≤ m) (hg : Visible w m g) : Visible w n (rho n g) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hg hv)
  obtain ⟨_,hw,hl⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,by omega⟩,
    by simp [List.take_take,hn]⟩

theorem visible_mono (T : Trees) {N M n : ℕ} {g : Vector} (h : N ≤ M)
    (hv : Visible (cut (bits T) N) n g) : Visible (cut (bits T) M) n g := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hv hu)
  obtain ⟨_,hw,hl⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_image.mpr ⟨i.castLE h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,hl⟩,rfl⟩

theorem level_iff (T : Trees) (n : ℕ) (g : Vector) :
    Level T n g ↔ ∃ N, Visible (cut (bits T) N) n g := by
  constructor
  · intro h
    let N := g.support.sup Encodable.encode + 1
    refine ⟨N,?_⟩
    intro u hu
    have he : node (Encodable.encode u) = u := by simp [node]
    have h1 := h u hu
    let i : Fin N := ⟨Encodable.encode u,Nat.lt_succ_of_le
      (Finset.le_sup (f := Encodable.encode) hu)⟩
    refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩
    · change T.val (node (Encodable.encode u)) = true
      rw [he,h1.2]
    · change n+1 ≤ (node (Encodable.encode u)).length
      rw [he,h1.1]
    · change (node (Encodable.encode u)).take (n+1) = u
      rw [he,← h1.1,List.take_length]
  · rintro ⟨N,hN⟩ u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hN hu)
    obtain ⟨_,hw,hl⟩ := Finset.mem_filter.mp hi
    exact ⟨by rw [List.length_take,min_eq_left hl],prefix_mem hw _⟩

def OddThread (T : Trees) := ∃ g : ℕ → Vector,
  (∀ n, Level T n (g n)) ∧ (∀ n m, n ≤ m → rho n (g m) = g n) ∧
    ∀ n, parity (g n) = 1

def initial (b : ℕ → ℕ) (n : ℕ) := List.ofFn fun i : Fin n => b i.val
def HasBranch (T : Trees) := ∃ b : ℕ → ℕ, ∀ n, T.val (initial b n) = true

theorem initial_take (b : ℕ → ℕ) {n m : ℕ} (hn : n ≤ m) :
    (initial b m).take n = initial b n := by
  apply List.ext_getElem
  · simp [initial,hn]
  · intro i hi hi'
    simp only [initial,List.getElem_take,List.getElem_ofFn]

theorem from_branch {T : Trees} (h : HasBranch T) : OddThread T := by
  obtain ⟨b,hb⟩ := h
  refine ⟨fun n => Finsupp.single (initial b (n+1)) 1,?_,?_,?_⟩
  · intro n u hu
    simp only [Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hu
    subst u; exact ⟨List.length_ofFn,hb _⟩
  · intro n m hn
    rw [rho_single,initial_take b (Nat.succ_le_succ hn)]
  · intro n; exact Finsupp.sum_single_index rfl

private theorem extract {T : Trees} (g : ℕ → Vector) (hg : ∀ n, Level T n (g n))
    (hr : ∀ n m, n ≤ m → rho n (g m) = g n) (hne : (g 0).support.Nonempty) : HasBranch T := by
  let W (n : ℕ) := {u // u ∈ (g n).support}
  have step (n : ℕ) (u : W n) : ∃ v : W (n+1), v.val.take (n+1) = u.val := by
    have hu : u.val ∈ (rho n (g (n+1))).support := by
      rw [hr n (n+1) (by omega)]
      exact u.property
    obtain ⟨v,hv,h⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    exact ⟨⟨v,hv⟩,h⟩
  let p : (n : ℕ) → W n := Nat.rec (motive := W) ⟨hne.choose,hne.choose_spec⟩
    (fun n u => (step n u).choose)
  have hh (n : ℕ) : (p (n+1)).val.take (n+1) = (p n).val := (step n (p n)).choose_spec
  have len (n : ℕ) := (hg n _ (p n).property).1
  let b (n : ℕ) := (p n).val[n]'(by rw [len];omega)
  have hinit (n : ℕ) : initial b (n+1) = (p n).val := by
    induction n with
    | zero =>
      apply List.ext_getElem
      · simp [initial,len]
      · intro i hi hj
        have hi0 : i = 0 := by rw [len] at hj;omega
        subst i; simp [initial,b]
    | succ n ih =>
      apply List.ext_getElem
      · simp [initial,len]
      · intro i hi hj
        by_cases he : i = n+1
        · subst i; simp only [initial,List.getElem_ofFn,b]
        have hl : i < n+1 := by rw [initial,List.length_ofFn] at hi;omega
        have heq := (initial_take b (show n+1 ≤ n+1+1 by omega)).trans (ih.trans (hh n).symm)
        have hu : i < ((initial b (n+1+1)).take (n+1)).length := by simp [initial,hl]
        simpa only [List.getElem_take] using List.getElem_of_eq heq hu
  refine ⟨b,?_⟩
  rintro (_|n)
  · simpa [initial] using prefix_mem (hg 0 _ (p 0).property).2 0
  · rw [hinit]; exact (hg n _ (p n).property).2

/-- Fact 50 (Fact 55 in v1), for the very same trees as the torus construction. -/
theorem odd_iff (T : Trees) : OddThread T ↔ HasBranch T := by
  refine ⟨?_,from_branch⟩
  rintro ⟨g,hg,hr,hp⟩
  apply extract g hg hr
  by_contra hn
  have eq := Finset.not_nonempty_iff_eq_empty.mp hn
  have hz := hp 0
  simp [parity,Finsupp.sum,eq] at hz

end Branch
end ToralAbC.Symbolic
