import BGInduce
import BPack

/-! The group numerical arm of §15.10.2, all infinite widths μ ≤ δ. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {T : Set Law} {μ a b q δ : Cardinal.{u}} {n : ℕ}
variable {X Y G D : Type u} [Group G] [CommGroup D]

theorem embed_from_table (hT : Models T G) (C : Subgroup G) [C.Normal]
    (hC : C ≤ Subgroup.center G) (hL : centralLayer (G ⧸ C) n = ⊥)
    (η : C →* D) (hη : Function.Injective η)
    (g : X × Slot μ → G) (hg : Subgroup.closure (Set.range g) = ⊤) (hd : Deletions C g)
    (H : (Fin (n+1) → Y) → Palette T μ (n+1) D) (e : X ↪ Y)
    (he : ∀ v, H (e ∘ v) = guestTable hT η g v)
    (hc : centralLayer (F T μ Y) (n+1) = ⊥) :
    ∃ f : G →* Host (readers T μ H), Function.Injective f := by
  let f := liftMarking T hT (relabel e g)
  have hf : Function.Surjective f := liftMarking_surjective _ _ _ (relabel_top e hg)
  let P : Profile T n μ Y D := ⟨G,inferInstance,C,hC,η,hη,Set.range e,f,hf,
    relabel_fixed hT e g,marked_layer f hf hL,
    marked_invariant hT (relabel_top e hg) (relabel_del e hd)⟩
  have hP : P ∈ readers T μ H := by
    intro v hv w
    choose u hu using fun i => (show ∃ x, e x = v i from hv ⟨i,rfl⟩)
    have ev : e ∘ u = v := funext hu
    rw [←ev,he]
    change (if h : liftMarking T hT (relabel e g) (expand T μ (e ∘ u) w) ∈ C
      then some (η ⟨_,h⟩) else none) = _
    simp only [expand_relabel,guestTable]
  exact guest_embeds _ P (readers_coherent T μ H) hc hP

theorem upper (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ) (hd : δ ≤ a) (ha : a ≤ 2^δ)
    (hb : a ≤ b) (hp : b^δ = b)
    (hBound : ∀ (G : Type u) [Group G], Models T G → centralLayer G (n+1) = ⊥)
    (internal : Bool) : Budget T n μ a b (ArrayNumber (n+1) a b Bitslot.{u}) internal := by
  have hia := (hμ.trans hm).trans hd
  have hib := hia.trans hb
  let D := abelianDonor T a
  have hD : #D ≤ a := abelianDonor_card hia T
  obtain ⟨S,hS,recv⟩ := _root_.Blocks.common_cover (n:=n) hia hb hd hp
    (palette_card T μ (n+1) D hμ hm hd ha hD)
  let H (r : S) := Host (readers T μ r.val)
  have hc : centralLayer (F T μ (Slot b)) (n+1) = ⊥ := hBound _ (relativelyFree_models T _)
  refine ⟨S,H,fun _ => inferInstance,hS,?_,?_⟩
  · intro r
    exact ⟨host_size _ hib (Cardinal.mk_ord_toType b).le ((hm.trans hd).trans hb) (hD.trans hb),
      fun _ => host_class _ (readers_coherent T μ r.val) hc (abelianDonor_models T a)⟩
  · intro G _ hsize hG
    obtain ⟨hT,C,hC,hL,hgen⟩ := hG
    let _ : C.Normal := Subgroup.normal_of_le_center hC
    obtain ⟨g,hg,hdel⟩ := pad_mark C hμ hia hsize hgen
    let _ : CommGroup C := { C.toGroup with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hC y.property) x.val) }
    have hsizeC : #C ≤ a := (Cardinal.mk_le_of_injective Subtype.val_injective).trans hsize
    obtain ⟨η,hη⟩ := abelianDonor_receives T hsizeC
      (Models_of_injective T hT C.subtype Subtype.val_injective)
    obtain ⟨R,hR,e,he⟩ := recv (guestTable hT η g)
    exact ⟨⟨R,hR⟩,embed_from_table hT C hC hL η hη g hg hdel R e he hc⟩

theorem exact_numerical (hn : 1 ≤ n)
    (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ) (hd : δ ≤ a) (ha : a ≤ 2^δ) (hb : a ≤ b) (hp : b^δ = b)
    (hBound : ∀ (G : Type u) [Group G], Models T G → centralLayer G (n+1) = ⊥)
    (hExact : ∃ (G : Type u) (g : Group G), let _ := g; Models T G ∧ centralLayer G n ≠ ⊥)
    (internal : Bool) :
    Budget T n μ a b q internal ↔ ArrayNumber (n+1) a b Bitslot.{u} ≤ q := by
  have _hc : 2 ≤ n+1 := Nat.succ_le_succ hn
  refine ⟨arbitrary_lower hμ ((hμ.trans hm).trans hd) hb hBound hExact,fun hq => ?_⟩
  obtain ⟨J,H,GH,hJ,hsize,hcover⟩ := upper hμ hm hd ha hb hp hBound internal
  exact ⟨J,H,GH,hJ.trans hq,hsize,hcover⟩

theorem least_number (hn : 1 ≤ n)
    (hμ : ℵ₀ ≤ μ) (hm : μ ≤ δ) (hd : δ ≤ a) (ha : a ≤ 2^δ) (hb : a ≤ b) (hp : b^δ = b)
    (hBound : ∀ (G : Type u) [Group G], Models T G → centralLayer G (n+1) = ⊥)
    (hExact : ∃ (G : Type u) (g : Group G), let _ := g; Models T G ∧ centralLayer G n ≠ ⊥)
    (internal : Bool) :
    sInf {q | Budget T n μ a b q internal} = ArrayNumber (n+1) a b Bitslot.{u} := by
  have he : {q | Budget T n μ a b q internal} = Set.Ici (ArrayNumber (n+1) a b Bitslot.{u}) :=
    Set.ext (fun _ => exact_numerical hn hμ hm hd ha hb hp hBound hExact internal)
  rw [he,csInf_Ici]

#print axioms embed_from_table
#print axioms upper
#print axioms exact_numerical
#print axioms least_number
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

