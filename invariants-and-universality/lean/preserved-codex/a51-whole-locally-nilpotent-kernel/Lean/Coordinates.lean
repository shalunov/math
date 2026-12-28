module

public import Adjoin

/-!
Coordinate systems obtained from the upper central series. A horizontal
system can be chosen before the larger nilpotent group is known. Its
coordinate word can subsequently be read polynomially in any system
whose image contains the horizontal group.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

variable {d e : ℕ} {G X : Type*} [Group G] {a b : G} {V : Vars X}
    {K H : Subgroup G} {z : X → Vec d}

def axes (d : ℕ) : Vars (Vec d) := range (fun i x => (x i : ℚ))

theorem Regular.axes (d : ℕ) : Regular (Box.axes d) id :=
  fun i => Form.var ⟨i,rfl⟩

theorem Regular.apply {w : Vec d → Vec e} (u : Regular (Box.axes d) w) (v : Regular V z) :
    Regular V (fun x => w (z x)) := by
  intro i
  apply (u i).subst (s := z)
  rintro _ ⟨j,rfl⟩
  exact v j

theorem Regular.tail {z : X → Vec (d+1)} (v : Regular V z) : Regular V (fun x => drop (z x)) :=
  fun i => v i.succ

namespace Scheme

variable {m : Scheme G d} {n : Scheme G (d+1)}

def Reads (m : Scheme G d) :=
  ∀ (e : ℕ) (r : Scheme G e), m.image ≤ r.image →
    ∃ f : Vec d → Vec e, Regular (axes d) f ∧ ∀ x, r.eval (f x) = m.eval x

def empty (G : Type*) [Group G] : Scheme G 0 where
  eval _ := 1
  unit := rfl
  mult _ _ := 0
  left _ := Subsingleton.elim _ _
  right _ := Subsingleton.elim _ _
  product _ _ := (one_mul _).symm
  law i := Fin.elim0 i

theorem empty_image (G : Type*) [Group G] : (empty G).image = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,rfl⟩
  exact Subgroup.one_mem _

theorem empty_reads (G : Type*) [Group G] : (empty G).Reads :=
  fun _ r _ => ⟨fun _ => 0,fun _ => .const 0,fun _ => r.unit⟩

theorem empty_conj (g : G) : (empty G).Conjugates g :=
  ⟨id,⟨rfl,fun i => Fin.elim0 i⟩,fun _ => by simp [empty,conjBy]⟩

theorem old_le (ev : ∀ x, n.eval x = a^(x 0) * m.eval (drop x)) : m.image ≤ n.image := by
  rintro _ ⟨x,rfl⟩
  exact ⟨attach 0 x,by simp [ev]⟩

theorem leading_mem (ev : ∀ x, n.eval x = a^(x 0) * m.eval (drop x)) : a ∈ n.image :=
  ⟨attach 1 0,by simp [ev,m.unit]⟩

theorem image_le (ev : ∀ x, n.eval x = a^(x 0) * m.eval (drop x))
    (h : m.image ≤ H) (p : a ∈ H) : n.image ≤ H := by
  rintro _ ⟨x,rfl⟩
  rw [ev]
  exact H.mul_mem (H.zpow_mem p _) (h (m.evalMem _))

theorem Reads.extend (h : m.Reads) (ev : ∀ x, n.eval x = a^(x 0) * m.eval (drop x)) :
    n.Reads := by
  intro e r k
  obtain ⟨v,hv⟩ := k (leading_mem ev)
  obtain ⟨f,u,w⟩ := h e r ((old_le ev).trans k)
  have p := Regular.axes (d+1)
  have t := r.powReg (p 0) (z := fun _ => v) (fun _ => .const _)
  refine ⟨_,r.mulReg t (u.apply p.tail),fun x => ?_⟩
  dsimp only [id_eq]
  rw [r.product,r.powers,hv,w,ev]

end Scheme

def Represents (K H : Subgroup G) :=
  ∃ d : ℕ, ∃ m : Scheme G d, m.image = H ∧ m.Reads ∧ ∀ b ∈ K, m.Conjugates b

theorem raise (k : ℕ) (p : Represents K (Upper K k)) {S : Set G} (f : S.Finite)
    (s : S ⊆ (Upper K (k+1) : Set G)) :
    ∃ d : ℕ, ∃ m : Scheme G d, Upper K k ≤ m.image ∧ S ⊆ (m.image : Set G) ∧
      m.image ≤ Upper K (k+1) ∧ m.Reads ∧ ∀ b ∈ K, m.Conjugates b := by
  induction S,f using Set.Finite.induction_on with
  | empty =>
    obtain ⟨d,m,e,r,c⟩ := p
    exact ⟨d,m,e.ge,empty_subset _,e.le.trans (upper_mono K (Nat.le_succ _)),r,c⟩
  | @insert a S _ _ ih =>
    obtain ⟨d,m,v,w,h,r,c⟩ := ih ((subset_insert _ _).trans s)
    have b : a ∈ Upper K (k+1) := s (mem_insert _ _)
    obtain ⟨n,ev⟩ := m.adjoin (c _ (upper_sub _ _ b))
    have u := Scheme.old_le ev
    refine ⟨d+1,n,v.trans u,insert_subset (Scheme.leading_mem ev) (fun _ p => u (w p)),
      Scheme.image_le ev h b,r.extend ev,?_⟩
    exact fun t ht => m.change ev (c t ht) (v (corr_mem b ht))

theorem coordinates (K : Subgroup G) [Group.IsNilpotent K] (fg : K.FG) :
    ∃ d : ℕ, ∃ m : Scheme G d, m.image = K ∧ m.Reads := by
  have : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr fg
  have all (k : ℕ) : Represents K (Upper K k) := by
    induction k with
    | zero =>
      rw [upper_zero]
      exact ⟨_,Scheme.empty G,Scheme.empty_image G,Scheme.empty_reads G,
        fun b _ => Scheme.empty_conj b⟩
    | succ k ih =>
      have h := fg_image K.subtype (nil_all_subgroups_fg K (Subgroup.upperCentralSeries K (k+1)))
      obtain ⟨S,t,f⟩ := (Subgroup.fg_iff (Upper K (k+1))).mp h
      obtain ⟨d,m,_,u,v,r,c⟩ := raise _ ih f ((Subgroup.closure_le _).mp t.le)
      exact ⟨d,m,le_antisymm v (t.ge.trans ((Subgroup.closure_le _).mpr u)),r,c⟩
  have p := all (Group.nilpotencyClass K)
  rw [upper_full] at p
  obtain ⟨d,m,a,r,_⟩ := p
  exact ⟨d,m,a,r⟩

end Weiss.Box
