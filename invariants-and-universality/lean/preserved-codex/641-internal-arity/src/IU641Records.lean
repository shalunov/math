import IU641Pad
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def threeN (M : Model.{u}) := S (S (S (0 : N M)))
def arr (M : Model.{u}) (X : M.obj) (i : N M) := read M X i.v
def tag (M : Model.{u}) (X : M.obj) (i : N M) := cls1 M (arr M X i)
def digit (M : Model.{u}) (x : M.obj) (r d : N M) := M.mem d.v (read M x r.v)
def Record (M : Model.{u}) (X : M.obj) (i r d : N M) :=
  i < threeN M ∧ ∀ j, j < threeN M → j ≠ i →
    (∀ m, m < d → (digit M (arr M X i) r m ↔ digit M (arr M X j) r m)) ∧
    ¬ (digit M (arr M X i) r d ↔ digit M (arr M X j) r d)

def ListOf (M : Model.{u}) (X T : M.obj) :=
  (∀ i, i < threeN M → M.mem (arr M X i) (grid M)) ∧
  (∀ i j, i < threeN M → j < threeN M → tag M X i = tag M X j → i = j) ∧
  ∀ q, M.mem q T ↔ ∃ i, i < threeN M ∧ q = tag M X i

def Stamp (M : Model.{u}) (X : M.obj) (r d : N M) (q : M.obj) :=
  ∃ i, Record M X i r d ∧ q = tag M X i

theorem boundN {p : N M → N M → Prop}
    (hd : ∀ {Δ : Type u} {C : Ctx M Δ} {i j : Δ → N M},
      Num C i → Num C j → D C (fun a => p (i a) (j a)))
    (n : N M) (h : ∀ i, i < n → ∃ j, p i j) :
    ∃ b, ∀ i, i < n → ∃ j, j ≤ b ∧ p i j := by
  revert h
  apply D.ind (r:=fun m => (∀ i, i < m → ∃ j, p i j) →
    ∃ b, ∀ i, i < m → ∃ j, j ≤ b ∧ p i j) _ _ _ n
  · repeat' first | with_reducible apply hd | fo1
  · exact fun _ => ⟨0,fun _ e => (lt0 _ e).elim⟩
  intro m ih all
  obtain ⟨b,hb⟩ := ih (fun i l => all i (trans l (next m)))
  obtain ⟨a,ha⟩ := all m (next m)
  refine ⟨plus b a,?_⟩
  intro i hi
  rcases ltS.mp hi with rfl|k
  · exact ⟨a,leQ _ _,ha⟩
  obtain ⟨j,hj,e⟩ := hb _ k
  exact ⟨j,ll hj (leP _ _),e⟩

theorem ListOf.partner {X Y T : M.obj} (h : ListOf M X T) (g : ListOf M Y T)
    (i : N M) (hi : i < threeN M) :
    ∃ j, j < threeN M ∧ tag M X i = tag M Y j :=
  (g.2.2 _).mp ((h.2.2 _).mpr ⟨i,hi,rfl⟩)

theorem ListOf.uniform {X Y T : M.obj} (h : ListOf M X T) (g : ListOf M Y T) :
    ∃ K : N M, ∀ i, i < threeN M → ∃ j, j < threeN M ∧ tag M X i = tag M Y j ∧
      ∀ r : N M, K ≤ r → read M (arr M X i) r.v = read M (arr M Y j) r.v := by
  let p (i b : N M) := ∃ j, j < threeN M ∧ tag M X i = tag M Y j ∧
    ∀ r : N M, b ≤ r → read M (arr M X i) r.v = read M (arr M Y j) r.v
  have ex (i) (hi : i < threeN M) : ∃ b, p i b := by
    obtain ⟨j,hj,e⟩ := h.partner g i hi
    have q := (cls1_spec M (arr M Y j) (arr M Y j)).mpr ⟨g.1 j hj,0,fun _ _ => rfl⟩
    change M.mem _ (tag M Y j) at q
    rw [← e] at q
    obtain ⟨b,eq⟩ := ((cls1_spec M _ _).mp q).2
    exact ⟨b,j,hj,e,eq⟩
  obtain ⟨b,hb⟩ := boundN (p:=p) (by
    intro Δ C i j hi hj
    unfold p tag arr
    repeat' first | with_reducible apply cls1V | fo1) _ ex
  refine ⟨b,?_⟩
  intro i hi
  obtain ⟨a,l,j,hj,e,f⟩ := hb i hi
  exact ⟨j,hj,e,fun r k => f r (ll l k)⟩

theorem ListOf.transfer {X Y T : M.obj} (h : ListOf M X T) (g : ListOf M Y T) :
    ∃ K : N M, ∀ r d q, K ≤ r → Stamp M X r d q → Stamp M Y r d q := by
  obtain ⟨K,e⟩ := h.uniform g
  refine ⟨K,?_⟩
  rintro r d q l ⟨i,⟨hi,rcd⟩,rfl⟩
  obtain ⟨j,hj,f,eq⟩ := e i hi
  refine ⟨j,⟨hj,?_⟩,f⟩
  intro k hk n
  obtain ⟨u,hu,a⟩ := g.partner h k hk
  obtain ⟨v,hv,b,z⟩ := e u hu
  obtain rfl := g.2.1 _ _ hk hv (a.trans b)
  have neq : u ≠ i := fun p => n (g.2.1 _ _ hk hj (a.trans (p ▸ f)))
  have c := rcd u hu neq
  unfold digit at c ⊢
  rw [eq _ l,z _ l] at c
  exact c

end IU641.FO
