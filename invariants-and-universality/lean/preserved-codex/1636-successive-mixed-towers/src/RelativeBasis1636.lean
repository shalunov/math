import IU1636Successive

/-! Relative density of the actual Fσ forcing over the locked stage.
The coefficients of a Boolean combination are arbitrary first-stage
events. Thus the proposed dense list can vary over the first stage. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount Order Set
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

/-- Below u, every nonzero open contains a nonzero first-stage
restriction of a member of the list. -/
def RelativeDense {I : Type} (u : B) (d : I → D) : Prop :=
  ∀ b : D, b ≠ ⊥ → b ≤ pull F e u →
    ∃ i : I, ∃ a : B, pull F e a ⊓ d i ≠ ⊥ ∧ pull F e a ⊓ d i ≤ b

theorem relative_upper (F : Table P) (he : Function.Surjective e) :
    ∃ d : Labels → PosetRO (Pair F e), ∀ u, RelativeDense u d := by
  have sz : #Labels = #(ℕ × Labels) := by
    rw [mk_prod,lift_id,lift_id,mk_nat,label_card,aleph0_mul_eq uncountable_lam.le]
  obtain ⟨j⟩ := Cardinal.eq.mp sz
  refine ⟨fun i => Pair.value F e (j i).1 (j i).2,fun u b hb _ => ?_⟩
  obtain ⟨r,hr⟩ := exists_below hb
  obtain ⟨n,a,ha⟩ := Pair.represented he r
  obtain ⟨i,hi⟩ := j.surjective (n,a)
  refine ⟨i,condition r.base,?_⟩
  simp only [hi]
  exact ⟨ha.trans_ne (positive r),ha.trans_le hr⟩

def Pair.Short (r : Pair F e) (z : Labels) : Prop := ∀ x ∈ r.data.bits, x.1.1 ≤ z

theorem Pair.short_some (r : Pair F e) : ∃ z, r.Short z := by
  classical
  let : Nonempty Labels := ⟨zeroColor uncountable_lam.le⟩
  obtain ⟨z,hz⟩ := (r.data.bits.image fun x => x.1.1).bddAbove
  exact ⟨z,fun x hx => hz (Finset.mem_image_of_mem _ hx)⟩

theorem Pair.insertAt (r : Pair F e) (a : Labels) (j : ℕ)
    (h : ∀ c, ((a,j),c) ∉ r.data.bits) (b : Bool) :
    ∃ t ≤ r, t.base = r.base ∧ condition t ≤ lit (Pair.real F e a j) b := by
  classical
  let d : Record (Fin 2) lam := ⟨insert ((a,j),b) r.data.bits,r.data.pos,r.data.neg⟩
  have hd : d ≤ r.data :=
    ⟨Finset.subset_insert _ _,Finset.Subset.refl _,Finset.Subset.refl _⟩
  have hf : ∀ y c v, (y,c) ∈ d.bits → (y,v) ∈ d.bits → c = v := by
    intro y c v hc hv
    rcases Finset.mem_insert.mp hc with hc|hc <;> rcases Finset.mem_insert.mp hv with hv|hv
    · exact (Prod.mk.inj (hc.trans hv.symm)).2
    · exact (h _ (by rw [← (Prod.mk.inj hc).1]; exact hv)).elim
    · exact (h _ (by rw [← (Prod.mk.inj hv).1]; exact hc)).elim
    · exact r.func y c v hc hv
  let t : Pair F e := ⟨r.base,d,hf,by
    intro n m u hu
    obtain ⟨i,hi,hw⟩ := r.past n m u hu
    exact ⟨i,hi,hw.mono hd⟩,fun n m u c hu hc => (r.apart n m u c hu hc).mono hd.1⟩
  exact ⟨t,⟨le_rfl,hd⟩,rfl,Pair.bit (p := t) (Finset.mem_insert_self _ _)⟩

/-- A fresh entry can be assigned either bit, without changing
the base or making a new negative instruction. -/
theorem Pair.fresh (r : Pair F e) {z a : Labels} (h : r.Short z) (ha : z < a) (b : Bool) :
    ∃ t ≤ r, t.base = r.base ∧ condition t ≤ lit (Pair.real F e a 0) b := by
  exact r.insertAt a 0 (fun c hc => ha.not_ge (h _ hc)) b

/-- A local decision that b vanishes or contains one short record. -/
def witness (b : D) (z : Labels) (p : P) : Prop :=
  pull F e (condition p) ⊓ b = ⊥ ∨
    ∃ r : Pair F e, r.base = p ∧ r.Short z ∧ condition r ≤ b

theorem witness_total (b : D) : (⨆ z, event (witness b z)) = ⊤ := by
  refine top_unique (dense_le fun p _ => ?_)
  by_cases h : pull F e (condition p) ⊓ b = ⊥
  · exact ⟨p,le_rfl,le_iSup_of_le (zeroColor uncountable_lam.le) (event_intro (.inl h))⟩
  obtain ⟨r,hr⟩ := exists_below h
  obtain ⟨s,hs,hsp⟩ := refine_principal ((pull_iff r _).mp (hr.trans inf_le_left))
  obtain ⟨z,hz⟩ := r.short_some
  have hm : r.move hs ≤ r := ⟨hs,le_rfl⟩
  exact ⟨s,hsp,le_iSup_of_le z (event_intro (.inr ⟨r.move hs,rfl,hz,
    (condition_mono hm).trans (hr.trans inf_le_right)⟩))⟩

end IU.Model1636.Steps
