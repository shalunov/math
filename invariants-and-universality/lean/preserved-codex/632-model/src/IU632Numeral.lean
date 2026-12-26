import IU632Printed
import IU632Sort
import IU632Quotient

/-! Uniform replacement of position assignments by numerical indices.
For each set of tags we sort the assignments in the internal lexicographic order.
No family of externally selected bijections is needed. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {κ t p B : M.obj} {n : N M}

def Fiber (n : N M) (κ y U : M.obj) :=
  ∀ t, M.mem t U ↔ Pattern n κ t ∧ Tags n κ t y

def Indexed (n : N M) (κ p t : M.obj) :=
  ∃ (k : N M) (y j U e : M.obj), p = M.ordered j y ∧
    (k = n ∨ S k = n ∨ S (S k) = n) ∧ Equinumerous M k.v y ∧
    Fiber n κ y U ∧ Sorted n (ways n k) U e ∧ M.mem j (ways n k).v ∧ app M.mem e j t

theorem d_sorted {Γ : Type u} {A : Ctx M Γ} {m : Γ → N M} {U e : Γ → M.obj}
    (n : N M) (hm : Num A m) (hU : V A U) (he : V A e) :
    D A (fun z => Sorted n (m z) (U z) (e z)) := by
  unfold Sorted graph ExistsUnique Before
  simp only [op_iff,app_iff]
  fo

theorem d_fiber {Γ : Type u} {A : Ctx M Γ} {y U : Γ → M.obj}
    (n : N M) (κ : M.obj) (hy : V A y) (hU : V A U) :
    D A (fun z => Fiber n κ (y z) (U z)) := by
  unfold Fiber Tags Pattern Slot graph ExistsUnique
  simp only [op_iff,app_iff]
  fo

theorem d_size {Γ : Type u} {A : Ctx M Γ} {k : Γ → N M} {y : Γ → M.obj}
    (hk : Num A k) (hy : V A y) :
    D A (fun z => Equinumerous M (k z).v (y z)) := by
  unfold Equinumerous graph ExistsUnique
  simp only [op_iff,app_iff]
  fo

theorem d_indexed {Γ : Type u} {A : Ctx M Γ} {a b : Γ → M.obj}
    (n : N M) (κ : M.obj) (ha : V A a) (hb : V A b) :
    D A (fun z => Indexed n κ (a z) (b z)) := by
  unfold Indexed
  simp only [app_iff]
  repeat' first | with_reducible apply d_sorted | with_reducible apply d_fiber
                | with_reducible apply d_size | with_reducible apply num_ways | fo1

theorem sorted_tag_set {k : N M} {y : M.obj} (hk : M.Ordinal κ)
    (hy : sub M.mem y κ) (hc : Equinumerous M k.v y) (le : k ≤ n) :
    ∃ U e, Fiber n κ y U ∧ Sorted n (ways n k) U e := by
  obtain ⟨X,hX,a⟩ := placement_count n k le
  obtain ⟨U,hU,b⟩ := placement_labels hk hy hc hX
  obtain ⟨e,he⟩ := sorted_exists (n:=n) (ordinal_succ hk)
    (fun t ht => ((hU _).mp ht).1.1) (a.trans b)
  exact ⟨U,e,hU,he⟩

theorem Fiber.unique {y U V : M.obj} (a : Fiber n κ y U) (b : Fiber n κ y V) : U = V :=
  M.ext _ _ fun x => (a x).trans (b x).symm

theorem Sorted.at_mem {m : N M} {U e j : M.obj} (a : Sorted n m U e)
    (h : app M.mem e j t) : M.mem t U := by
  obtain ⟨z,hz,p⟩ := h
  obtain ⟨i,u,_,hu,q⟩ := a.1.1 _ hz
  have k := op_inj (M:=M) (((op_iff M _ _ _).mp q).symm.trans ((op_iff M _ _ _).mp p))
  exact k.2 ▸ hu

theorem Indexed.functional {u : M.obj} (hk : M.Ordinal κ)
    (a : Indexed n κ p t) (b : Indexed n κ p u) : t = u := by
  obtain ⟨k,y,j,U,e,rfl,_,ey,hU,he,hj,act⟩ := a
  obtain ⟨l,z,i,V,f,h,_,ez,hV,hf,_,appf⟩ := b
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) h
  obtain rfl := size_eq ey ez
  obtain rfl := hU.unique hV
  exact (read_spec he.1 act).symm.trans
    ((sorted_unique (ordinal_succ hk) (fun t ht => ((hU _).mp ht).1.1) he hf hj).trans
      (read_spec hf.1 appf))

theorem Indexed.injective {q : M.obj} (hk : M.Ordinal κ)
    (a : Indexed n κ p t) (b : Indexed n κ q t) : p = q := by
  obtain ⟨k,y,j,U,e,rfl,_,ey,hU,he,hj,act⟩ := a
  obtain ⟨l,z,i,V,f,rfl,_,ez,hV,hf,hi,appf⟩ := b
  have mem := he.at_mem act
  obtain rfl := ((hU _).mp mem).2.unique ((hV _).mp (hf.at_mem appf)).2
  obtain rfl := size_eq ey ez
  obtain rfl := hU.unique hV
  have eq := (sorted_unique (ordinal_succ hk)
    (fun t ht => ((hU _).mp ht).1.1) he hf hi).trans (read_spec hf.1 appf)
  obtain ⟨z,⟨_,appz⟩,_⟩ := he.1.2 i hi
  have eqz := (read_spec he.1 appz).symm.trans eq
  have ji := (he.2.1 _ mem).unique ⟨hj,act⟩ ⟨hi,eqz ▸ appz⟩
  rw [ji]

theorem to_index {Y : M.obj} (hk : M.Ordinal κ) (h : High n κ t)
    (g : Tags n κ t Y) (b : sub M.mem Y B) :
    ∃ p, GDom n B p ∧ Indexed n κ p t := by
  obtain ⟨k,e⟩ := tags_size h.1 g
  have kset := ((high_iff g e).mp h).2
  obtain ⟨U,f,hU,hf⟩ := sorted_tag_set hk (g.subset h.1) e (pattern_arity h.1 g e).1
  obtain ⟨j,⟨hj,a⟩,_⟩ := hf.2.1 _ ((hU _).mpr ⟨h.1,g⟩)
  exact ⟨_,⟨j,Y,b,⟨k,kset,e,hj⟩,rfl⟩,k,Y,j,U,f,rfl,kset,e,hU,hf,hj,a⟩

theorem from_index (hk : M.Ordinal κ) (b : sub M.mem B κ) (h : GDom n B p) :
    ∃ t Y, High n κ t ∧ Tags n κ t Y ∧ sub M.mem Y B ∧ Indexed n κ p t := by
  obtain ⟨j,Y,s,⟨k,kset,e,hj⟩,rfl⟩ := h
  have le : k ≤ n := by
    rcases kset with rfl|rfl|rfl
    · exact refl _
    · exact .inr (next _)
    · exact .inr (trans (next _) (next _))
  obtain ⟨U,f,hU,hf⟩ := sorted_tag_set hk (fun x hx => b _ (s x hx)) e le
  obtain ⟨t,⟨ht,a⟩,_⟩ := hf.1.2 _ hj
  obtain ⟨r,g⟩ := (hU _).mp ht
  exact ⟨t,Y,(high_iff g e).mpr ⟨r,kset⟩,g,s,k,Y,j,U,f,rfl,kset,e,hU,hf,hj,a⟩

def number (n : N M) (κ t : M.obj) := pick M.empty fun p => Indexed n κ p t
def record (n : N M) (κ p : M.obj) := pick M.empty (Indexed n κ p)

theorem number_eq (hk : M.Ordinal κ) (h : Indexed n κ p t) : number n κ t = p :=
  pick_spec h (fun _ e => Indexed.injective hk e h)

theorem record_eq (hk : M.Ordinal κ) (h : Indexed n κ p t) : record n κ p = t :=
  pick_spec h (fun _ e => Indexed.functional hk e h)

theorem v_number (n : N M) (κ : M.obj) : V (base M) (number n κ) :=
  V.pick (r:=fun t p => Indexed n κ p t) (V.const _)
    (d_indexed n κ (V.last _) (V.root M).up)

theorem v_record (n : N M) (κ : M.obj) : V (base M) (record n κ) :=
  V.pick (r:=Indexed n κ) (V.const _)
    (d_indexed n κ (V.root M).up (V.last _))

theorem number_domain (hk : M.Ordinal κ) (ht : High n κ t) : GDom n κ (number n κ t) := by
  obtain ⟨Y,g⟩ := ht.1.tags
  obtain ⟨q,h,e⟩ := to_index hk ht g (g.subset ht.1)
  rwa [number_eq hk e]

theorem record_domain (hk : M.Ordinal κ) (hp : GDom n κ p) : High n κ (record n κ p) := by
  obtain ⟨t,_,h,_,_,e⟩ := from_index hk (fun _ z => z) hp
  rwa [record_eq hk e]

theorem g_domain_set (hk : M.Ordinal κ) (n : N M) :
    ∃ D, ∀ p, M.mem p D ↔ GDom n κ p := by
  obtain ⟨S,hS⟩ := high_set n κ
  obtain ⟨D,hD⟩ := IU823FO.replace S (v_number n κ)
  refine ⟨D,fun p => (hD p).trans ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,rfl⟩
    exact number_domain hk ((hS _).mp ht)
  · intro hp
    obtain ⟨t,_,h,_,_,e⟩ := from_index hk (fun _ z => z) hp
    exact ⟨_,(hS _).mpr h,(number_eq hk e).symm⟩

end InvariantsUniversality.Chapter6.InternalJ
