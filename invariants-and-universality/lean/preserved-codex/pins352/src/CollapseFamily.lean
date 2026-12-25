import Slot
open Set Function Filter Cardinal
open scoped Classical

namespace Pins.Family
noncomputable section
universe u
variable {I : Type u} {Q : I → Type u}

/-- Combine the enumeration collapse and finite-support product.
Outside the finite word the current conditions remain at their defaults.
Every coordinate projection permits arbitrary further refinement. -/
structure Stage {I : Type u} {Q : I → Type u} (d : ∀ i, Q i) where
  word : List I
  atIndex : ∀ i, Q i
  off : ∀ i, i ∉ word → atIndex i = d i

namespace Stage
variable {d : ∀ i, Q i}

instance : Nonempty (Stage d) := ⟨⟨[],d,fun _ _ => rfl⟩⟩

def code (p : Stage d) : List (Σ i, Q i) :=
  p.word.map fun i => ⟨i,p.atIndex i⟩

theorem code_inj : Injective (code (d := d)) := by
  intro p q h
  have wordEq : p.word = q.word := by
    have k := congrArg (List.map Sigma.fst) h
    simpa [code,List.map_map,Function.comp_def] using k
  have eq : p.atIndex = q.atIndex := by
    funext i
    by_cases hi : i ∈ p.word
    · have e : (⟨i,p.atIndex i⟩ : Σ i, Q i) ∈ code q := h ▸ List.mem_map_of_mem hi
      obtain ⟨j,_,he⟩ := List.mem_map.mp e
      obtain ⟨rfl,he'⟩ := Sigma.mk.inj he
      exact (eq_of_heq he').symm
    · exact (p.off i hi).trans (q.off i (wordEq ▸ hi)).symm
  cases p
  cases q
  congr

theorem size {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hi : #I ≤ μ) (hs : ∀ i, #(Q i) ≤ μ) :
    #(Stage d) ≤ μ := by
  refine (mk_le_of_injective code_inj).trans ((mk_list_le_max _).trans (max_le hμ ?_))
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans ((mul_le_mul' hi (ciSup_le' hs)).trans_eq (mul_eq_self hμ))

variable [∀ i, Preorder (Q i)]

instance : Preorder (Stage d) where
  le p q := q.word <+: p.word ∧ ∀ i, p.atIndex i ≤ q.atIndex i
  le_refl p := ⟨⟨[],List.append_nil _⟩,fun _ => le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1,fun i => (h.2 i).trans (k.2 i)⟩

def extend (p : Stage d) (w : List I) : Stage d :=
  ⟨p.word ++ w,p.atIndex,fun i h => p.off i fun hi => h (List.mem_append_left _ hi)⟩

theorem extend_le (p : Stage d) (w : List I) : extend p w ≤ p :=
  ⟨List.prefix_append _ _,fun _ => le_rfl⟩

theorem refine_at (p : Stage d) (i : I) (r : Q i) (hr : r ≤ p.atIndex i) :
    ∃ q ≤ p, q.atIndex i = r := by
  let val := update p.atIndex i r
  have off (j : I) (h : j ∉ p.word ++ [i]) : val j = d j := by
    have ne : j ≠ i := fun e => h (by simp [e])
    exact (update_of_ne ne _ _).trans (p.off j (fun h' => h (List.mem_append_left _ h')))
  refine ⟨⟨p.word ++ [i],val,off⟩,⟨List.prefix_append _ _,?_⟩,update_self _ _ _⟩
  intro j
  change val j ≤ p.atIndex j
  by_cases e : j = i
  · subst j
    simpa [val] using hr
  · exact (update_of_ne e _ _).le

def proj (i : I) (a : Path (Stage d)) : Path (Q i) :=
  ⟨fun n => (a.val n).atIndex i,fun _ _ h => (a.down h).2 i⟩

theorem proj_gen (i : I) : Tendsto (proj (d := d) i) (gen (Stage d)) (gen (Q i)) :=
  @gen_project (Stage d) (Q i) inferInstance inferInstance (fun p : Stage d => p.atIndex i) (fun _ _ h => h.2 i)
    (fun p r hr => refine_at p i r hr) _ (fun _ _ => rfl)

theorem proj_name {X : Type*} [MeasurableSpace X] {i : I} {t : Path (Q i) → X}
    (ht : Name t) : Name (fun a : Path (Stage d) => t (proj i a)) := by
  intro B hB
  obtain ⟨s,ls,hs⟩ := ht B hB
  exact ⟨{p | p.atIndex i ∈ s},fun _ _ h he => ls (h.2 i) he,(proj_gen i).eventually hs⟩

theorem proj_pair (i : I) :
    Tendsto (fun a : Path (Stage d × Stage d) => (proj i a.fst).pair (proj i a.snd))
      (gen _) (gen _) := by
  refine @gen_project (Stage d × Stage d) (Q i × Q i) inferInstance inferInstance (fun z : Stage d × Stage d => (z.1.atIndex i,z.2.atIndex i))
    (fun _ _ h => ⟨h.1.2 i,h.2.2 i⟩) ?_ _ (fun _ _ => rfl)
  intro p r hr
  obtain ⟨u,hu,eu⟩ := refine_at p.1 i r.1 hr.1
  obtain ⟨v,hv,ev⟩ := refine_at p.2 i r.2 hr.2
  exact ⟨(u,v),⟨hu,hv⟩,Prod.ext eu ev⟩

theorem proj_left {R : Type u} [Preorder R] (i : I) :
    Tendsto (fun a : Path (Stage d × R) => (proj i a.fst).pair a.snd)
      (gen _) (gen _) := by
  refine @gen_project (Stage d × R) (Q i × R) inferInstance inferInstance (fun z : Stage d × R => (z.1.atIndex i,z.2))
    (fun _ _ h => ⟨h.1.2 i,h.2⟩) ?_ _ (fun _ _ => rfl)
  intro p r hr
  obtain ⟨u,hu,eu⟩ := refine_at p.1 i r.1 hr.1
  exact ⟨(u,r.2),⟨hu,hr.2⟩,Prod.ext eu rfl⟩

variable [Nonempty I]

def slot (d : ∀ i, Q i) (n : ℕ) : Slot (Stage d) I where
  cell i := {p | p.word[n]? = some i}
  lower i := by
    intro p q h he
    obtain ⟨k,hk⟩ := List.getElem?_eq_some_iff.mp he
    exact List.getElem?_eq_some_iff.mpr ⟨k.trans_le h.1.length_le,(h.1.getElem k).symm.trans hk⟩
  dense p := by
    let q := extend p (List.replicate (n+1) (Classical.choice inferInstance))
    have hn : n < q.word.length := by simp [q,extend]; omega
    exact ⟨q,extend_le _ _,q.word[n],List.getElem?_eq_getElem hn⟩
  unique i j p hi hj := Option.some.inj (hi.symm.trans hj)

theorem covers (d : ∀ i, Q i) (i : I) :
    ∀ᶠ a in gen (Stage d), ∃ n, (slot d n).read a = i := by
  have hd : DenseD {p : Stage d | ∃ n, p ∈ (slot d n).cell i} := by
    constructor
    · exact fun _ _ h ⟨n,hn⟩ => ⟨n,(slot d n).lower _ h hn⟩
    · intro p
      refine ⟨extend p [i],extend_le _ _,p.word.length,?_⟩
      change (p.word ++ [i])[p.word.length]? = some i
      rw [List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
  filter_upwards [gen_hit hd] with a ha
  obtain ⟨k,n,h⟩ := ha
  exact ⟨n,(slot d n).read_eq ⟨k,h⟩⟩

end Stage
end
end Pins.Family
#print axioms Pins.Family.Stage.size
#print axioms Pins.Family.Stage.proj_pair
#print axioms Pins.Family.Stage.covers
