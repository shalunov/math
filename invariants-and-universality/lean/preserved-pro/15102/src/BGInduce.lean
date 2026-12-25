import BGPad
import BGTable
import WGroupCut

/-! Transfer a padded presentation to the host block labels. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {T : Set Law} {μ : Cardinal.{u}} {X Y G D : Type u} [Group G] [CommGroup D]
variable {C : Subgroup G} [C.Normal] {n : ℕ}

def relabel (e : X ↪ Y) (g : X × Slot μ → G) (j : Y × Slot μ) :=
  along e (fun i => g (i,j.2)) j.1

theorem relabel_read (e : X ↪ Y) (g : X × Slot μ → G) (x : X) (k : Slot μ) :
    relabel e g (e x,k) = g (x,k) := along_read _ _ _

theorem relabel_out (e : X ↪ Y) (g : X × Slot μ → G) {y : Y} (k : Slot μ)
    (h : y ∉ Set.range e) : relabel e g (y,k) = 1 := along_out _ _ h

theorem relabel_top (e : X ↪ Y) {g : X × Slot μ → G}
    (hg : Subgroup.closure (Set.range g) = ⊤) :
    Subgroup.closure (Set.range (relabel e g)) = ⊤ := by
  apply top_unique
  rw [←hg]
  apply Subgroup.closure_mono
  rintro _ ⟨⟨x,k⟩,rfl⟩
  exact ⟨_,relabel_read _ _ x k⟩

theorem relabel_del (e : X ↪ Y) {g : X × Slot μ → G} (hd : Deletions C g) :
    Deletions C (relabel e g) := by
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨x,rfl⟩ := hi
    obtain ⟨d,hd⟩ := hd x
    refine ⟨d,?_⟩
    rintro ⟨j,k⟩
    by_cases hj : j ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hj
      rw [relabel_read]
      simpa only [e.injective.eq_iff] using hd (y,k)
    · simp [relabel_out e g k hj]
  · refine ⟨MonoidHom.id _,?_⟩
    rintro ⟨j,k⟩
    by_cases hj : j = i
    · subst j
      simp [relabel_out e g k hi]
    · simp [hj]

theorem relabel_fixed (hT : Models T G) (e : X ↪ Y) (g : X × Slot μ → G) :
    ∀ x, liftMarking T hT (relabel e g) (mask T μ (Set.range e) x) =
      liftMarking T hT (relabel e g) x := by
  let f := liftMarking T hT (relabel e g)
  have he : f.comp (mask T μ (Set.range e)) = f := by
    apply relativelyFree_ext
    rintro ⟨j,k⟩
    by_cases hj : j ∈ Set.range e
    · simp [mask_gen,hj]
    · simp [f,mask_gen,hj,liftMarking_gen,relabel_out e g k hj]
  exact fun x => DFunLike.congr_fun he x

theorem marked_invariant (hT : Models T G) {g : Y × Slot μ → G}
    (hg : Subgroup.closure (Set.range g) = ⊤) (hd : Deletions C g) :
    (cuts T μ Y).Invariant (C.comap (liftMarking T hT g)) := by
  let π := QuotientGroup.mk' C
  let f := π.comp (liftMarking T hT g)
  have gen : Subgroup.closure (Set.range (π ∘ g)) = ⊤ := by
    rw [Set.range_comp,←MonoidHom.map_closure,hg,←MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective C)
  intro S x hx
  obtain ⟨d,h⟩ := Width.GroupBase.retain (b:=Prod.fst) gen hd S
  have eqn : d.comp f = f.comp (mask T μ (S : Set Y)) := by
    apply relativelyFree_ext
    intro j
    have e : f (markedGenerator T _ j) = (π ∘ g) j := by
      rw [show f = π.comp (liftMarking T hT g) from rfl,MonoidHom.comp_apply,liftMarking_gen]
      rfl
    rw [MonoidHom.comp_apply,e,h,MonoidHom.comp_apply,mask_gen]
    by_cases hj : j.1 ∈ S <;> simp [hj,e]
  have h0 : f x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  rw [Subgroup.mem_comap]
  apply (QuotientGroup.eq_one_iff _).mp
  change (f.comp (mask T μ (S : Set Y))) x = 1
  rw [←eqn,MonoidHom.comp_apply,h0,map_one]

theorem marked_layer (f : F T μ Y →* G) (hf : Function.Surjective f)
    (hL : centralLayer (G ⧸ C) n = ⊥) :
    centralLayer (F T μ Y) n ≤ C.comap f := by
  let q := (QuotientGroup.mk' C).comp f
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective C).comp hf
  intro x hx
  have h : q x ∈ (centralLayer (F T μ Y) n).map q := ⟨x,hx,rfl⟩
  rw [centralLayer_map_eq_of_surjective q hq,hL] at h
  rw [Subgroup.mem_comap]
  exact (QuotientGroup.eq_one_iff _).mp (Subgroup.mem_bot.mp h)

def guestTable (hT : Models T G) (η : C →* D) (g : X × Slot μ → G)
    (v : Fin (n+1) → X) (w : Local T μ (n+1)) : Option D :=
  let z := liftMarking T hT (fun j : Fin (n+1) × Slot μ => g (v j.1,j.2)) w
  if h : z ∈ C then some (η ⟨_,h⟩) else none

theorem expand_relabel (hT : Models T G) (g : X × Slot μ → G) (e : X ↪ Y)
    (v : Fin (n+1) → X) (w : Local T μ (n+1)) :
    liftMarking T hT (relabel e g) (expand T μ (e ∘ v) w) =
      liftMarking T hT (fun j : Fin (n+1) × Slot μ => g (v j.1,j.2)) w := by
  apply DFunLike.congr_fun (f:= (liftMarking T hT (relabel e g)).comp (expand T μ (e ∘ v)))
  apply relativelyFree_ext
  intro j
  rw [MonoidHom.comp_apply,expand,liftMarking_gen,liftMarking_gen,liftMarking_gen]
  exact relabel_read e g _ _

#print axioms relabel_del
#print axioms marked_invariant
#print axioms marked_layer
#print axioms expand_relabel
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

