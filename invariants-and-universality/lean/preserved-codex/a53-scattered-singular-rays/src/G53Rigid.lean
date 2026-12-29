import G53Boundary
import G53Branch

/-!
Rigid copies of the normal closure at all vertices. An element of the
copy at v fixes the level of v and has trivial sections off v at that
level. Restriction to the section at v identifies the copy with K.
-/

noncomputable section
namespace G53

def Rigid (v : Node) (h : Γ) : Prop :=
  sec h v ∈ K ∧ (∀ u : Node, u.length = v.length → run h u = u) ∧
    (∀ u : Node, u.length = v.length → u ≠ v → sec h u = 1)

namespace Rigid

/-- The action on one level and the sections there determine an element. -/
theorem level_ext (n : ℕ) {g h : Γ}
    (hr : ∀ v : Node, v.length = n → run g v = run h v)
    (hs : ∀ v : Node, v.length = n → sec g v = sec h v) : g = h := by
  apply run_faithful
  intro v
  rcases le_total n v.length with l|l
  · have hl : (v.take n).length = n := by rw [List.length_take,Nat.min_eq_left l]
    conv_lhs => arg 2; rw [← List.take_append_drop n v]
    conv_rhs => arg 2; rw [← List.take_append_drop n v]
    rw [run_append,run_append,hr _ hl,hs _ hl]
  · have e := hr (v ++ List.replicate (n-v.length) false) (by simp; omega)
    rw [run_append,run_append] at e
    exact List.append_inj_left e (by simp)

theorem unique {v : Node} {g h : Γ} (s : Rigid v g) (t : Rigid v h)
    (e : sec g v = sec h v) : g = h := by
  apply level_ext v.length
  · exact fun u hu => (s.2.1 _ hu).trans (t.2.1 _ hu).symm
  intro u hu
  by_cases hv : u = v
  · exact hv.symm ▸ e
  exact (s.2.2 _ hu hv).trans (t.2.2 _ hu hv).symm

theorem append {v w : Node} {g : Γ} (t : Rigid v g) (s : Rigid w (sec g v)) :
    Rigid (v ++ w) g := by
  have aux (r : Node) (hr : r.length = (v ++ w).length) :
      ∃ x y : Node, r = x ++ y ∧ x.length = v.length ∧ y.length = w.length := by
    rw [List.length_append] at hr
    refine ⟨r.take v.length,r.drop v.length,(List.take_append_drop _ _).symm,?_,?_⟩
    · rw [List.length_take,hr,Nat.min_eq_left (by omega)]
    · rw [List.length_drop]; omega
  refine ⟨by rw [sec_append]; exact s.1,?_,?_⟩
  · intro r hr
    obtain ⟨x,y,rfl,hx,hy⟩ := aux r hr
    rw [run_append,t.2.1 _ hx]
    by_cases e : x = v
    · rw [e,s.2.1 _ hy]
    · rw [t.2.2 _ hx e,run_one]
  · intro r hr ne
    obtain ⟨x,y,rfl,hx,hy⟩ := aux r hr
    rw [sec_append]
    by_cases e : x = v
    · subst x
      exact s.2.2 _ hy (fun l => ne (l ▸ rfl))
    · rw [t.2.2 _ hx e,sec_one]

/-- Rigid lifts can be chosen in K at any depth. -/
theorem insert (v : Node) (k : Γ) (hk : k ∈ K) :
    ∃ h ∈ K, Rigid v h ∧ sec h v = k := by
  induction v with
  | nil =>
    refine ⟨k,hk,⟨by rw [sec_nil]; exact hk,?_,?_⟩,sec_nil _⟩
    · intro u hu
      rw [List.eq_nil_of_length_eq_zero hu,run_nil]
    · intro u hu e
      exact (e (List.eq_nil_of_length_eq_zero hu)).elim
  | cons i v ih =>
    obtain ⟨z,hz,t,p⟩ := ih
    obtain ⟨h,b,r,f⟩ := branch i z hz
    have e : sec h [i] = z := by rw [f,ite_eq_left rfl]
    have l : Rigid [i] h := by
      refine ⟨e.symm ▸ hz,?_,?_⟩
      · intro u hu
        obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hu
        exact r j
      · intro u hu ne
        obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hu
        rw [f,ite_eq_right (fun q : j = i => ne (congrArg (fun z : Bool => [z]) q))]
    rw [← List.singleton_append]
    exact ⟨h,b,l.append (e.symm ▸ t),by rw [sec_append,e,p]⟩

end Rigid

theorem rigid_realize (v : Node) (k : Γ) (hk : k ∈ K) :
    ∃ h, Rigid v h ∧ sec h v = k := by
  obtain ⟨h,_,t,r⟩ := Rigid.insert v k hk
  exact ⟨h,t,r⟩

theorem rigid_down {v w : Node} (e : v <+: w) {h : Γ} (t : Rigid w h) :
    Rigid v h := by
  obtain ⟨u,rfl⟩ := e
  obtain ⟨k,hk,l,q⟩ := Rigid.insert u _ t.1
  obtain ⟨g,p,r⟩ := rigid_realize v _ hk
  have m : Rigid (v ++ u) g := p.append (r.symm ▸ l)
  have eq : g = h := m.unique t (by rw [sec_append,r,q])
  exact eq ▸ p

/-- The section formula when conjugation carries v to run g v. -/
theorem rigid_conj (g : Γ) {v : Node} {h : Γ} (t : Rigid v h) :
    Rigid (run g v) (g*h*g⁻¹) := by
  have f (u : Node) (l : u.length = v.length) :
      sec (g*h*g⁻¹) (run g u) = sec g u * sec h u * (sec g u)⁻¹ := by
    have b : sec g⁻¹ (run g u) = (sec g u)⁻¹ := by
      apply (inv_eq_of_mul_eq_one_left _).symm
      rw [← sec_mul,inv_mul_cancel,sec_one]
    rw [sec_mul,run_back,sec_mul,t.2.1 _ l,b]
  refine ⟨(f v rfl).symm ▸ K_normal.conj_mem _ t.1 _,?_,?_⟩
  · intro u hu
    have l : (run g⁻¹ u).length = v.length := by simpa using hu
    rw [run_mul,run_mul,t.2.1 _ l,run_forth]
  · intro u hu ne
    have l : (run g⁻¹ u).length = v.length := by simpa using hu
    have d : run g⁻¹ u ≠ v := fun q => ne ((run_forth g u).symm.trans (congrArg _ q))
    have r := f _ l
    rwa [run_forth,t.2.2 _ l d,mul_one,mul_inv_cancel] at r

/-- The rigid copy as a subgroup of the first Grigorchuk group. -/
def Kv (v : Node) : Subgroup Γ where
  carrier := {h | Rigid v h}
  one_mem' := ⟨by rw [sec_one]; exact K.one_mem,fun _ _ => run_one _,fun _ _ _ => sec_one _⟩
  mul_mem' := by
    intro g h s t
    change Rigid v g at s
    change Rigid v h at t
    refine ⟨?_,fun u l => ?_,fun u l ne => ?_⟩
    · rw [sec_mul,t.2.1 v rfl]
      exact K.mul_mem s.1 t.1
    · rw [run_mul,t.2.1 u l,s.2.1 u l]
    · rw [sec_mul,t.2.1 u l,s.2.2 u l ne,t.2.2 u l ne,one_mul]
  inv_mem' := by
    intro g t
    change Rigid v g at t
    have f (u : Node) (l : u.length = v.length) :
        sec g⁻¹ u = (sec g u)⁻¹ := by
      apply (inv_eq_of_mul_eq_one_left _).symm
      have h := sec_mul g⁻¹ g u
      rw [inv_mul_cancel,sec_one,t.2.1 u l] at h
      exact h.symm
    refine ⟨?_,fun u l => ?_,fun u l ne => ?_⟩
    · rw [f v rfl]; exact K.inv_mem t.1
    · exact (congrArg (run g⁻¹) (t.2.1 u l).symm).trans (run_back g u)
    · rw [f u l,t.2.2 u l ne,inv_one]

@[simp] theorem mem_Kv {v : Node} {g : Γ} : g ∈ Kv v ↔ Rigid v g := Iff.rfl

def rigidSection (v : Node) : Kv v →* K where
  toFun h := ⟨sec h.val v,(mem_Kv.mp h.property).1⟩
  map_one' := Subtype.ext (sec_one _)
  map_mul' g h := Subtype.ext ((sec_mul g.val h.val v).trans (by
    rw [(mem_Kv.mp h.property).2.1 v rfl]; rfl))

/-- Section at v is a multiplicative equivalence of the rigid copy with K. -/
def rigidEquiv (v : Node) : Kv v ≃* K :=
  MulEquiv.ofBijective (rigidSection v) (by
    constructor
    · intro g h e
      exact Subtype.ext ((mem_Kv.mp g.property).unique (mem_Kv.mp h.property)
        (congrArg Subtype.val e))
    · intro k
      obtain ⟨h,t,r⟩ := rigid_realize v _ k.property
      exact ⟨⟨h,t⟩,Subtype.ext r⟩)

@[simp] theorem rigidEquiv_apply (v : Node) (h : Kv v) : (rigidEquiv v h).val = sec h.val v := rfl

theorem rigid_commute {u v : Node} (l : u.length = v.length) (ne : u ≠ v)
    {g h : Γ} (s : Rigid u g) (t : Rigid v h) : g*h = h*g := by
  apply Rigid.level_ext v.length
  · intro w e
    rw [run_mul,run_mul,t.2.1 w e,s.2.1 w (e.trans l.symm),t.2.1 w e]
  intro w e
  rw [sec_mul,sec_mul,t.2.1 w e,s.2.1 w (e.trans l.symm)]
  by_cases p : w = u
  · rw [t.2.2 w e (fun q => ne (p.symm.trans q)),one_mul,mul_one]
  · rw [s.2.2 w (e.trans l.symm) p,one_mul,mul_one]

end G53
