import GroupTables16412

/-! Symmetric difference on a model power set supplies the padding
factor at continuum size and a one-element guest for every prime. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
universe u
namespace IU16410.Spectrum
open ZFCModel

variable (M : ZFCModel.{u})
theorem identity_graph (X : M.obj) :
    ∃ f, M.Map f X X ∧ ∀ x, M.mem x X → x = M.app f x := by
  obtain ⟨f,h⟩ := M.relate X X (M.env X) (fun s => s 0 = s 1) (by sets16410)
  exact ⟨f,h.map fun x hx => ⟨x,hx,rfl,fun _ _ e => e.symm⟩⟩

theorem const_graph (X Y y : M.obj) (hy : M.mem y Y) :
    ∃ f, M.Map f X Y ∧ ∀ x, M.mem x X → M.app f x = y := by
  obtain ⟨f,h⟩ := M.relate X Y (M.env y) (fun s => s 1 = s 2) (by sets16410)
  exact ⟨f,h.map fun _ _ => ⟨y,hy,rfl,fun _ _ e => e⟩⟩

theorem power_group (w : M.obj) : ∃ G : GroupCode M, G.carrier = M.power w := by
  let A := M.power w
  have hz : M.mem M.empty A := (M.laws.power_spec _ _).mpr
    fun _ hx => (M.laws.empty_spec _ hx).elim
  obtain ⟨D,hd⟩ := M.cartesian A A
  obtain ⟨r,hr⟩ := M.relate D A (M.env w)
    (fun s => ∃ x y, s 0 = M.ordered x y ∧ ∀ n,
      M.mem n (s 1) ↔ M.mem n (s 2) ∧ ¬(M.mem n x ↔ M.mem n y)) (by sets16410)
  obtain ⟨m,hm,he⟩ := select hr (by
    intro t ht
    obtain ⟨x,y,_,_,rfl⟩ := (hd t).mp ht
    obtain ⟨z,hz'⟩ := M.cut w (push x (M.env y))
      (fun s => ¬ (M.mem (s 0) (s 1) ↔ M.mem (s 0) (s 2))) (by sets16410)
    exact ⟨z,(M.laws.power_spec _ _).mpr fun _ h => ((hz' _).mp h).1,x,y,rfl,hz'⟩)
  have close {x y} (hx : M.mem x A) (hy : M.mem y A) : M.mem (M.productAt m x y) A :=
    (evaluate_mul (M := M) hd hm hx hy).1
  have spec {x y} (hx : M.mem x A) (hy : M.mem y A) (n) :
      M.mem n (M.productAt m x y) ↔ ¬(M.mem n x ↔ M.mem n y) := by
    obtain ⟨a,b,e,h⟩ := he _ ((hd _).mpr ⟨x,y,hx,hy,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    refine (h n).trans ⟨And.right,fun ne => ⟨?_,ne⟩⟩
    by_cases hw : M.mem n w
    · exact hw
    · exact (ne ⟨fun h' => (hw ((M.laws.power_spec _ _).mp hx n h')).elim,
        fun h' => (hw ((M.laws.power_spec _ _).mp hy n h')).elim⟩).elim
  obtain ⟨v,hv,eq⟩ := identity_graph M A
  refine ⟨⟨A,m,M.empty,v,hz,⟨D,hd,hm⟩,hv,?_,?_,?_⟩,rfl⟩
  · intro x y z hx hy hz'
    apply M.laws.ext
    intro n
    rw [spec (close hx hy) hz',spec hx (close hy hz'),spec hx hy,spec hy hz']
    by_cases h : M.mem n x <;> by_cases h' : M.mem n y <;> simp [h,h']
  · intro x hx
    constructor <;> apply M.laws.ext <;> intro n
    · rw [spec hz hx]
      simp [M.laws.empty_spec]
    · rw [spec hx hz]
      simp [M.laws.empty_spec]
  · intro x hx
    rw [← eq x hx]
    have h : M.productAt m x x = M.empty := by
      apply M.laws.ext
      intro n
      rw [spec hx hx]
      simp [M.laws.empty_spec]
    exact ⟨h,h⟩

variable {M}
theorem single_bound {A B x y : M.obj} (ha : ∀ z, M.mem z A → z = x) (hy : M.mem y B) :
    M.AtMost A B := by
  obtain ⟨f,hf,_⟩ := const_graph M A B y hy
  exact ⟨f,hf,fun i j hi hj _ => (ha i hi).trans (ha j hj).symm⟩

theorem zero_in_one (N : ZFCModel.{u}) : N.mem N.empty N.one :=
  (N.mem_succ _ _).mpr (.inr rfl)

theorem only_zero {x : M.obj} (h : M.mem x M.one) : x = M.empty :=
  ((M.mem_succ _ _).mp h).resolve_left (M.laws.empty_spec _)

theorem trivial_profile {p : M.obj} (hp : Prime M p) :
    ∃ G : GroupCode M, G.Profile M.one p := by
  obtain ⟨G,hG⟩ := power_group M M.empty
  have he (x) (hx : M.mem x G.carrier) : x = M.empty := by
    rw [hG] at hx
    exact M.laws.ext _ _ fun _ => ⟨(M.laws.power_spec _ _).mp hx _,
      fun h => (M.laws.empty_spec _ h).elim⟩
  have sub : G.subgroup G.carrier :=
    ⟨fun _ h => h,G.unit_mem,fun _ h => (G.unary.2 _ h).1,fun _ _ => prod_mem G⟩
  have size : M.Equinum G.carrier M.one :=
    antisymm (M := M) (single_bound (M := M) he (zero_in_one M))
      (single_bound (M := M) (fun _ => only_zero (M := M)) G.unit_mem)
  have zp : M.mem M.empty p := by
    have zt : M.mem M.empty M.two := (M.mem_succ _ _).mpr (.inl (zero_in_one M))
    rcases hp with e|⟨hw,ht,_⟩
    · exact e ▸ zt
    · exact M.omega_ord.2.1 _ hw _ ht _ zt
  refine ⟨G,size,fun _ h _ => ⟨_,sub,h,_,M.laws.infinity.1.2 _ M.laws.infinity.1.1,size⟩,
    ⟨_,sub,single_bound (M := M) he zp,?_,?_⟩,?_⟩
  · intro z hz
    exact ⟨hz,fun x hx => (he _ (prod_mem G hz hx)).trans (he _ (prod_mem G hx hz)).symm⟩
  · intro x y hx hy
    exact prod_mem G (prod_mem G hx hy) (prod_mem G (G.unary.2 _ hx).1 (G.unary.2 _ hy).1)
  · intro x hx
    have pow (n) (hn : M.mem n M.omega) : G.powerOne x n := by
      obtain ⟨f,hf,h⟩ := const_graph M (M.succ n) G.carrier G.id G.unit_mem
      have last : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
      have cz : M.mem M.empty (M.succ n) := by
        apply (M.mem_succ _ _).mpr
        rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|e|e
        · exact .inr e
        · exact .inl e
        · exact (M.laws.empty_spec _ e).elim
      refine ⟨f,hf,h _ cz,?_,h _ last⟩
      intro j hj
      have hs := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hj)
      have hm : M.mem (M.succ j) (M.succ n) := by
        apply (M.mem_succ _ _).mpr
        rcases M.omega_ord.2.2 _ _ hs hn with e|e|e
        · exact .inr e
        · exact .inl e
        · rcases (M.mem_succ _ _).mp e with e|e
          · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hj _ e)).elim
          · subst j; exact (not_self M _ hj).elim
      rw [h _ ((M.mem_succ n j).mpr (.inl hj)),h _ hm]
      exact (he _ G.unit_mem).trans (he _ (prod_mem G G.unit_mem hx)).symm
    have ht := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
    refine ⟨fun _ => pow _ (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ ht)),fun h => ?_⟩
    exact pow _ (hp.resolve_left h).1

end IU16410.Spectrum
