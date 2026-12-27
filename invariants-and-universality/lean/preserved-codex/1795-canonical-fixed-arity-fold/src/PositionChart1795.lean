import ClockGraphs1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

def OrderGraph (n P ord : S.{u}) :=
  Injection n P ord ∧ ∀ l ∈ P, ∃ i ∈ n, pairSet i l ∈ ord

theorem orderD (a : T c R x) (b : T c R y) (f : T c R z) :
    D c R (fun t => OrderGraph (x t) (y t) (z t)) :=
  (injectionD a b f).and (b.all (a.wk.some (f.wk.wk.edge (var c) (var c).wk)))

structure Positions (V : S.{u}) (N : Clock O) (n P ord : S.{u})
    (keys : List S.{u}) : Prop where
  size : n.Equiv (N.tick keys.length)
  inside : ord ∈ V
  order : OrderGraph n P ord
  reads : ∀ j (hj : j < keys.length), pairSet (N.tick j) keys[j] ∈ ord

variable {n P ord : S.{u}} {keys : List S.{u}}

theorem Positions.enum (h : Positions V N n P ord keys) : Enumerates V n P ord :=
  ⟨h.inside,h.order.1.1,h.order.2⟩

theorem Positions.cover (h : Positions V N n P ord keys)
    (down : ∀ n ∈ O, Normalize.sub n O) (z : S.{u}) :
    z ∈ P ↔ ∃ l ∈ keys, z.Equiv l := by
  constructor
  · intro hz
    obtain ⟨i,hi,g⟩ := h.order.2 _ hz
    obtain ⟨j,e⟩ := (ticks down h.size).mp hi
    exact ⟨_,List.getElem_mem j.isLt,unique h.order.1.1
      ((PSet.Mem.congr_left (pairSet_congr e (.refl _))).mp g) (h.reads _ j.isLt)⟩
  rintro ⟨l,hl,e⟩
  obtain ⟨j,u,rfl⟩ := List.mem_iff_getElem.mp hl
  exact (PSet.Mem.congr_left e).mpr (typed h.order.1.1 (h.reads j u)).2

theorem makePositions (c : Frame V m) (ho : O ∈ V) (down : ∀ n ∈ O, Normalize.sub n O)
    (hp : P ∈ V) (e : n.Equiv (N.tick keys.length))
    (full : ∀ z, z ∈ P ↔ ∃ l ∈ keys, z.Equiv l)
    (distinct : ∀ i j : Fin keys.length, (keys.get i).Equiv (keys.get j) → i = j) :
    ∃ ord, Positions V N n P ord keys := by
  obtain ⟨g,hg,fn,r⟩ := clockGraph c ho down hp e keys.get
    (fun i => (full _).mpr ⟨_,List.get_mem _ _,.refl _⟩)
  refine ⟨g,e,hg,⟨⟨fn,?_⟩,?_⟩,fun j hj => r ⟨j,hj⟩⟩
  · intro z _ x hx y hy h k
    obtain ⟨i,a⟩ := (ticks down e).mp hx
    obtain ⟨j,b⟩ := (ticks down e).mp hy
    have u := unique fn ((PSet.Mem.congr_left (pairSet_congr a (.refl _))).mp h) (r i)
    have v := unique fn ((PSet.Mem.congr_left (pairSet_congr b (.refl _))).mp k) (r j)
    have hij := distinct i j (u.symm.trans v)
    subst j
    exact a.trans b.symm
  intro z hz
  obtain ⟨l,hl,u⟩ := (full _).mp hz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
  exact ⟨_,(ticks down e).mpr ⟨⟨i,hi⟩,.refl _⟩,
    (PSet.Mem.congr_left (pairSet_congr (.refl _) u)).mpr (r ⟨i,hi⟩)⟩

theorem originalOrder {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
    (c : Frame V m) (ho : O ∈ V) (down : ∀ n ∈ O, Normalize.sub n O)
    {k : ℕ} (p : Fin k ≃ I) (d : DomainsIn V θ v) (e : n.Equiv (N.tick k)) :
    ∃ ord, Positions V N n (axisSet M I) ord (orderKeys M p) := by
  obtain ⟨len,full⟩ := keyOrder p d
  apply makePositions c ho down d.positions (by rw [len]; exact e) full
  intro i j eq
  change ((orderKeys M p)[i.val]).Equiv ((orderKeys M p)[j.val]) at eq
  simp only [orderKeys,List.getElem_ofFn] at eq
  exact Fin.ext (congrArg (@Fin.val k) (p.injective (d.distinct _ _ eq)))

end IU1795.Ordinary.Canonical
end
