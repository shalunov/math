import BGEmbed

/-! One local table entry records the full central-value partial function on
the relatively free group on c blocks. Repetitions allow all smaller supports. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable (T : Set Law) (μ : Cardinal.{u}) (m : ℕ) (D : Type u)

abbrev Local := RelativelyFree T (Fin m × Slot μ)
abbrev Palette := Local T μ m → Option D

theorem local_card (hμ : ℵ₀ ≤ μ) : #(Local T μ m) ≤ μ := by
  have hfin : #(ULift.{u} (Fin m)) ≤ μ :=
    (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans hμ
  have e : #(Fin m × Slot μ) = #(ULift.{u} (Fin m) × Slot μ) :=
    Cardinal.mk_congr (Equiv.prodCongr Equiv.ulift.symm (Equiv.refl _))
  exact relativelyFree_card_le hμ (e ▸ slot_card_pair hμ hfin (Cardinal.mk_ord_toType μ).le)

theorem countable_local : Countable (Local T ℵ₀ m) :=
  Cardinal.mk_le_aleph0_iff.mp (local_card T ℵ₀ m le_rfl)

theorem palette_card {δ a : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ)
    (hd : δ ≤ a) (ha : a ≤ 2^δ) (hD : #D ≤ a) : #(Palette T μ m D) ≤ 2^δ := by
  have hd' := hμ.trans hm
  have h1 : 1 ≤ a := one_lt_aleph0.le.trans (hd'.trans hd)
  have hop : #(Option D) ≤ a := by
    rw [Cardinal.mk_option]
    exact (add_le_add hD h1).trans_eq (Cardinal.add_eq_self (hd'.trans hd))
  rw [Palette,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id]
  calc
    _ ≤ (2 ^ δ) ^ #(Local T μ m) := Cardinal.power_le_power_right (hop.trans ha)
    _ ≤ (2 ^ δ) ^ δ := Cardinal.power_le_power_left
      (Cardinal.power_ne_zero _ (by norm_num)) ((local_card T μ m hμ).trans hm)
    _ = 2 ^ δ := by rw [←Cardinal.power_mul,Cardinal.mul_eq_self hd']

variable {Y : Type u} {m}

def expand (v : Fin m → Y) : Local T μ m →* F T μ Y :=
  liftMarking T (relativelyFree_models T _) (fun j => markedGenerator T _ (v j.1,j.2))

theorem expand_onto {n : ℕ} (v : Fin (n+1) → Y) {x : F T μ Y}
    (hx : mask T μ (Set.range v) x = x) : ∃ w, expand T μ v w = x := by
  let g := liftMarking T (relativelyFree_models T (Fin (n+1) × Slot μ))
    (fun j : Y × Slot μ => if j.1 ∈ Set.range v then
      markedGenerator T _ (Function.invFun v j.1,j.2) else 1)
  have he : (expand T μ v).comp g = mask T μ (Set.range v) := by
    apply relativelyFree_ext
    intro j
    unfold g
    rw [MonoidHom.comp_apply,liftMarking_gen,mask_gen]
    by_cases hj : j.1 ∈ Set.range v
    · rw [ite_eq_left hj,ite_eq_left hj,expand,liftMarking_gen,Function.invFun_eq hj]
    · rw [ite_eq_right hj,ite_eq_right hj,map_one]
  exact ⟨g x,(DFunLike.congr_fun he x).trans hx⟩

theorem tuple_of_support {n : ℕ} (S : Finset Y) (hs : 0 < S.card) (h : S.card ≤ n+1) :
    ∃ v : Fin (n+1) → Y, Set.range v = (S : Set Y) := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hs
  have : Nonempty (↥S) := ⟨⟨y,hy⟩⟩
  let f : S → Fin (n+1) := fun i => Fin.castLE h (S.equivFin i)
  have hf : Function.Injective f := by
    intro i j e
    exact S.equivFin.injective (Fin.ext (congrArg (Fin.val (n:=n+1)) e))
  refine ⟨fun i => (Function.invFun f i).val,?_⟩
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact (Function.invFun f i).property
  · intro hz
    exact ⟨f ⟨z,hz⟩,congrArg Subtype.val (Function.leftInverse_invFun hf ⟨z,hz⟩)⟩

variable {D} [CommGroup D] {n : ℕ}

def readers (H : (Fin (n+1) → Y) → Palette T μ (n+1) D) : Set (Profile T n μ Y D) :=
  {P | ∀ v, Set.range v ⊆ P.A → ∀ w, P.raw (expand T μ v w) = H v w}

theorem readers_coherent (H : (Fin (n+1) → Y) → Palette T μ (n+1) D) :
    Coherent (readers T μ H) := by
  intro S hs hsize x hx d P hP hp hrel Q hQ hq
  obtain ⟨v,hv⟩ := tuple_of_support S hs hsize
  have hfix : mask T μ (Set.range v) x = x := by
    rw [hv]
    exact ((cuts T μ Y).brunnian_read S x).mp hx |>.1
  obtain ⟨w,rfl⟩ := expand_onto T μ v hfix
  apply (Q.raw_iff _ _).mp
  rw [hQ v (hv ▸ hq),←hP v (hv ▸ hp)]
  exact (P.raw_iff _ _).mpr hrel

#print axioms local_card
#print axioms countable_local
#print axioms palette_card
#print axioms readers_coherent
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

