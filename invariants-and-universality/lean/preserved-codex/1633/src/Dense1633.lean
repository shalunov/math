import Instructions1633

/-! Deciding finite instructions in the ground preorder. A new cylinder
is specified by finitely many separating bits, even for repeated colours. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633.Cond
open Cardinal IU1631
universe u
variable {I : Type u} {κ : Cardinal.{u}} {F : (I → Color κ) → Color κ}
  {e : Color κ → Option (Record I κ)}

theorem more {p q : Cond F e} (h : q ≤ p) : q.data ≤ p.data := h

theorem splitBits (p : Cond F e) (a b : Color κ) (hne : a ≠ b) :
    ∃ q ≤ p, q.data.neg = p.data.neg ∧
      ∃ j, ((a,j),true) ∈ q.data.bits ∧ ((b,j),false) ∈ q.data.bits := by
  classical
  obtain ⟨j,hj⟩ := (p.data.bits.image fun z => z.1.2).exists_notMem
  have fresh (i : Color κ) (d : Bool) : ((i,j),d) ∉ p.data.bits :=
    fun h => hj (Finset.mem_image_of_mem (fun z => z.1.2) h)
  let d : Record I κ :=
    ⟨insert ((a,j),true) (insert ((b,j),false) p.data.bits), p.data.pos, p.data.neg⟩
  have hd : d ≤ p.data := ⟨fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h),
    Finset.Subset.refl _, Finset.Subset.refl _⟩
  refine ⟨⟨d,?_, fun n m t ht => (p.past n m t ht).mono hd,
    fun n m t c ht hc => (p.apart n m t c ht hc).mono hd.1⟩, hd, rfl, j, ?_, ?_⟩
  · intro i x y hx hy
    simp only [d, Finset.mem_insert, Prod.mk.injEq] at hx hy
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hx <;>
      rcases hy with ⟨hy,rfl⟩|⟨hy,rfl⟩|hy
    · rfl
    · exact (hne (Prod.mk.inj hy).1).elim
    · exact (fresh _ _ hy).elim
    · exact (hne (Prod.mk.inj hy.symm).1).elim
    · rfl
    · exact (fresh _ _ hy).elim
    · exact (fresh _ _ (hy ▸ hx)).elim
    · exact (fresh _ _ (hy ▸ hx)).elim
    · exact p.func i x y hx hy
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- Every exclusion uses a genuinely fresh column. -/
theorem exclude (p : Cond F e) (n : ℕ) (t : I → Color κ)
    (h : Contains e p.data n (F t)) : ∃ q ≤ p, ∃ m, (n,m,t) ∈ q.data.neg := by
  classical
  obtain ⟨m,hm⟩ := (p.data.pos.image fun z => z.2.1).exists_notMem
  let d : Record I κ := ⟨p.data.bits, p.data.pos, insert (n,m,t) p.data.neg⟩
  have hd : d ≤ p.data := ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_insert _ _⟩
  refine ⟨⟨d,p.func,?_,?_⟩,hd,m,Finset.mem_insert_self _ _⟩
  · intro r k u hu
    rcases Finset.mem_insert.mp hu with heq|ho
    · obtain ⟨rfl,rfl,rfl⟩ : r = n ∧ k = m ∧ u = t := by
        simpa only [Prod.mk.injEq] using heq
      exact h.mono hd
    · exact (p.past r k u ho).mono hd
  · intro r k u c hu hc
    rcases Finset.mem_insert.mp hu with heq|ho
    · obtain ⟨rfl,rfl,rfl⟩ : r = n ∧ k = m ∧ u = t := by
        simpa only [Prod.mk.injEq] using heq
      exact (hm (Finset.mem_image_of_mem (fun z => z.2.1) hc)).elim
    · exact p.apart r k u c ho hc

def Meets (s : Bits κ) (t : I → Color κ) (c : Cylinder I) : Prop :=
  ∀ i j b, (i,j,b) ∈ c → ((t i,j),b) ∈ s

theorem separate (p : Cond F e) (t : I → Color κ) (s : Finset (I → Color κ)) (ht : t ∉ s) :
    ∃ q ≤ p, q.data.neg = p.data.neg ∧ ∃ c : Cylinder I,
      Meets q.data.bits t c ∧ ∀ u ∈ s, Avoid q.data.bits u c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,rfl,∅,by simp [Meets],by simp⟩
  | @insert u s _ ih =>
    obtain ⟨h₀,h₁⟩ := not_or.mp (mt Finset.mem_insert.mpr ht)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h₀
    obtain ⟨q,hq,hneg,c,hc,ha⟩ := ih h₁
    obtain ⟨r,hr,hn,j,hj,hk⟩ := q.splitBits _ _ hi
    refine ⟨r,hr.trans hq,hn.trans hneg,insert (i,j,true) c,?_,?_⟩
    · intro l m b hb
      rcases Finset.mem_insert.mp hb with heq|ho
      · obtain ⟨rfl,rfl,rfl⟩ : l = i ∧ m = j ∧ b = true := by
          simpa only [Prod.mk.injEq] using heq
        exact hj
      · exact (more hr).1 (hc _ _ _ ho)
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|ho
      · exact ⟨i,j,true,Finset.mem_insert_self _ _,hk⟩
      · obtain ⟨l,m,b,hb,hv⟩ := ha v ho
        exact ⟨l,m,b,Finset.mem_insert_of_mem hb,(more hr).1 hv⟩

theorem cover (p : Cond F e) (n m : ℕ) (t : I → Color κ) (h : (n,m,t) ∉ p.data.neg) :
    ∃ q ≤ p, ∃ c, (n,m,c) ∈ q.data.pos ∧ Meets q.data.bits t c := by
  classical
  let s := (p.data.neg.filter fun z => z.1 = n ∧ z.2.1 = m).image fun z => z.2.2
  have ht : t ∉ s := by
    intro ht
    obtain ⟨⟨r,k,u⟩,ha,hb⟩ := Finset.mem_image.mp ht
    obtain ⟨hu,hr,hk⟩ := Finset.mem_filter.mp ha
    change r = n at hr
    change k = m at hk
    change u = t at hb
    subst r k u
    exact h hu
  obtain ⟨q,hq,hn,c,hc,ha⟩ := p.separate t s ht
  let d : Record I κ := ⟨q.data.bits, insert (n,m,c) q.data.pos, q.data.neg⟩
  have hd : d ≤ q.data := ⟨Finset.Subset.refl _, Finset.subset_insert _ _, Finset.Subset.refl _⟩
  refine ⟨⟨d,q.func,fun l k u hu => (q.past l k u hu).mono hd,?_⟩,
    le_trans (show d ≤ q.data from hd) (more hq),c,Finset.mem_insert_self _ _,hc⟩
  intro r k u w hu hw
  rcases Finset.mem_insert.mp hw with heq|ho
  · obtain ⟨rfl,rfl,rfl⟩ : r = n ∧ k = m ∧ w = c := by
      simpa only [Prod.mk.injEq] using heq
    exact ha u (Finset.mem_image.mpr ⟨(r,k,u),Finset.mem_filter.mpr
      ⟨hn ▸ (show _ ∈ q.data.neg from hu),rfl,rfl⟩,rfl⟩)
  · exact q.apart r k u w hu ho

end IU1633.Cond
