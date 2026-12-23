module
public import HolyCountableProbeIncidenceExact

@[expose] public section
open scoped Classical Cardinal
open Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem holyCountQ_lt_A {I : Type u} [LinearOrder I] (q n : HolyOmega.{u}) (i : I) :
    holyCountQ q < holyCountA i n := holyLeft_lt_holyRight _ _

theorem holyCountQ_lt_P {I : Type u} [LinearOrder I] (q n : HolyOmega.{u}) (i : I) :
    holyCountQ q < holyCountP i n := holyLeft_lt_holyRight _ _

theorem holyCountA_lt_P {I : Type u} [LinearOrder I] (n p : HolyOmega.{u}) (i : I) :
    holyCountA i n < holyCountP i p := holyRight_strictMono (Prod.Lex.right _ (holyLeft_lt_holyRight _ _))

theorem holyCountP_lt_A_of_lt {I : Type u} [LinearOrder I] (p n : HolyOmega.{u}) {i j : I} (h : i < j) :
    holyCountP i p < holyCountA j n := holyRight_strictMono (Prod.Lex.left _ _ h)

theorem holyCountA_strictMono {I : Type u} [LinearOrder I] (i : I) : StrictMono (holyCountA i) :=
  fun _ _ h => holyRight_strictMono (Prod.Lex.right _ (holyLeft_strictMono h))

theorem holyCountP_strictMono {I : Type u} [LinearOrder I] (i : I) : StrictMono (holyCountP i) :=
  fun _ _ h => holyRight_strictMono (Prod.Lex.right _ (holyRight_strictMono h))

theorem holy_bottom_insert_type {V : Type u} [LinearOrder V] [WellFoundedLT V] (S : Set V) (y : V)
    (hy : ∀ x ∈ S, y < x) : typeLT (insert y S : Set V) = 1 + typeLT S := by
  let f : WithBot S → (insert y S : Set V) :=
    WithBot.recBotCoe ⟨y,Set.mem_insert _ _⟩ (fun x => ⟨x.val,Set.mem_insert_of_mem y x.property⟩)
  have hm : StrictMono f := by
    intro a b h
    induction b using WithBot.recBotCoe with
    | bot => exact False.elim (not_lt_of_ge bot_le h)
    | coe b =>
      induction a using WithBot.recBotCoe with
      | bot => exact hy b.val b.property
      | coe a =>
        change a < b
        exact WithBot.coe_lt_coe.mp h
  have hs : Function.Surjective f := by
    intro x
    rcases Set.mem_insert_iff.mp x.property with he | hx
    · exact ⟨⊥,Subtype.ext he.symm⟩
    · exact ⟨(⟨x.val,hx⟩ : S),rfl⟩
  exact (Ordinal.type_eq.mpr ⟨(StrictMono.orderIsoOfSurjective f hm hs).symm.toRelIsoLT⟩).trans
    Ordinal.type_lt_withBot

theorem holy_omega_card : Cardinal.mk HolyOmega.{u} = ℵ₀ :=
  (Ordinal.card_type (fun (a b : HolyOmega.{u}) => a < b)).symm.trans
    (by rw [Ordinal.type_toType,Ordinal.card_omega0])

theorem holy_omega_slice_type (f : HolyOmega.{u} ↪ HolyOmega.{u}) :
    typeLT (Set.range f) = Ordinal.omega0.{u} := by
  have hup : typeLT (Set.range f) ≤ Ordinal.omega0.{u} :=
    (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·))
      (fun x : Set.range f => x.val) (fun _ _ h => h)).ordinal_type_le.trans_eq (Ordinal.type_toType _)
  have hcard : Cardinal.mk (Set.range f) = (ℵ₀ : Cardinal.{u}) :=
    (Cardinal.mk_range_eq _ f.injective).trans holy_omega_card
  have hlo : Ordinal.omega0.{u} ≤ typeLT (Set.range f) := by
    exact Cardinal.ord_aleph0.symm.trans_le ((congrArg Cardinal.ord hcard.symm).trans_le
      (Cardinal.ord_le_type (fun (x y : Set.range f) => x < y)))
  exact le_antisymm hup hlo

theorem holyCount_a_range_type {I : Type u} [LinearOrder I] [WellFoundedLT I] (i : I) :
    typeLT (Set.range (holyCountA i)) = Ordinal.omega0.{u} :=
  (holy_type_range_strictMono (holyCountA_strictMono i)).trans (Ordinal.type_toType _)

theorem holyCount_p_range_type {I : Type u} [LinearOrder I] [WellFoundedLT I] (i : I) :
    typeLT (Set.range (holyCountP i)) = Ordinal.omega0.{u} :=
  (holy_type_range_strictMono (holyCountP_strictMono i)).trans (Ordinal.type_toType _)

theorem holyCount_slice_range_type {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (i j : I) :
    typeLT (Set.range (fun n => holyCountA j (s (i,n)))) = Ordinal.omega0.{u} := by
  let u : HolyOmega.{u} ↪ HolyOmega.{u} :=
    ⟨fun x => s (i,x),fun _ _ h => congrArg Prod.snd (s.injective h)⟩
  have h : Set.range (fun n => holyCountA j (s (i,n))) = holyCountA j '' Set.range u := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨u x,⟨x,rfl⟩,hx⟩,fun ⟨x,⟨n,hn⟩,hx⟩ => ⟨n,(congrArg (holyCountA j) hn).trans hx⟩⟩
  exact (holy_type_set_congr h).trans
    ((holy_type_image_strictMono (holyCountA_strictMono j) _).trans (holy_omega_slice_type u))

theorem holyCount_p_full_type {I : Type u} [LinearOrder I] [WellFoundedLT I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (t : HolyEarlier I) :
    typeLT ((holyCountGraph e s).neighborSet (holyCountP t.val.1 (e t.val))) = Ordinal.omega0.{u} := by
  exact (holy_type_set_congr (holyCount_p_neighbors e s t)).trans
    ((holy_bottom_insert_type _ _ (by rintro _ ⟨n,rfl⟩; exact holyCountQ_lt_A _ _ _)).trans
      (by rw [holyCount_a_range_type,Ordinal.one_add_omega0]))

theorem holyCount_q_full_type {I : Type u} [LinearOrder I] [WellFoundedLT I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (t : HolyEarlier I) :
    typeLT ((holyCountGraph e s).neighborSet (holyCountQ (e t.val))) = Ordinal.omega0.{u} := by
  exact (holy_type_set_congr (holyCount_q_neighbors e s t)).trans
    ((holy_bottom_insert_type _ _ (by rintro _ ⟨n,rfl⟩; exact holyCountP_lt_A_of_lt _ _ t.property)).trans
      (by rw [holyCount_slice_range_type,Ordinal.one_add_omega0]))

theorem holyCount_p_neighbors_below {I : Type u} [LinearOrder I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (t : HolyEarlier I) :
    (holyCountGraph e s).neighborSet (holyCountP t.val.1 (e t.val)) ⊆ Set.Iio (holyCountP t.val.1 (e t.val)) := by
  rw [holyCount_p_neighbors]
  intro x h
  rcases Set.mem_insert_iff.mp h with rfl | ⟨_,rfl⟩
  · exact holyCountQ_lt_P _ _ _
  · exact holyCountA_lt_P _ _ _

theorem holyCount_q_neighbors_above {I : Type u} [LinearOrder I] (e : (I × I) ↪ HolyOmega.{u})
    (s : (I × HolyOmega.{u}) ↪ HolyOmega.{u}) (t : HolyEarlier I) :
    (holyCountGraph e s).neighborSet (holyCountQ (e t.val)) ⊆ Set.Ioi (holyCountQ (e t.val)) := by
  rw [holyCount_q_neighbors]
  intro x h
  rcases Set.mem_insert_iff.mp h with rfl | ⟨_,rfl⟩
  · exact holyCountQ_lt_P _ _ _
  · exact holyCountQ_lt_A _ _ _

#print axioms holyCount_p_full_type
#print axioms holyCount_q_full_type
end
end IU.Root.Ch17.JointGroups
