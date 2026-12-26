import MBV.MapCover

/-! Turn local one-host covers into a single universal name. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
namespace MixedBV
open Set Order EastonGround EastonBV EastonBV.Name

variable {P V : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B

namespace GlobalCover

/-- A maximal antichain supplies both a disjoint partition of truth
and actual common refinements with its members. -/
theorem partition (D : P → Prop) (hd : SparseNames.DenseBelow D) :
    ∃ C : Set P, (∀ a : C, D a.val) ∧ (⨆ a : C, condition a.val) = ⊤ ∧
      (∀ a b : C, a ≠ b → Disjoint (condition a.val) (condition b.val)) ∧
      ∀ p : P, ∃ a : C, ∃ q ≤ p, q ≤ a.val := by
  obtain ⟨C,hC,ha,hc⟩ := SparseNames.exists_deciding_antichain D hd
  refine ⟨C,fun a => hC _ a.property,?_,?_,?_⟩
  · apply eq_top_of_all_roSet
    intro p
    rw [roSet_iSup]
    intro r _
    obtain ⟨a,h,r',hr,hr'⟩ := hc r
    exact ⟨r',hr,⟨a,h⟩,(condition_le_iff _ _).1 (condition_mono hr')⟩
  · intro a b ne
    exact condition_disjoint_of_incompatible
      (ha a.property b.property (fun e => ne (Subtype.ext e)))
  · intro p
    obtain ⟨a,h,e⟩ := hc p
    exact ⟨⟨a,h⟩,e⟩

variable {I : Type u}

theorem on_piece {D : I → B} (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (F : I → B) (i : I) :
    D i ⊓ (⨆ j, D j ⊓ F j) = D i ⊓ F i := by
  apply le_antisymm
  · rw [inf_iSup_eq]
    apply iSup_le
    intro j
    rcases eq_or_ne i j with rfl|ne
    · exact inf_le_right
    exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      (disjoint_iff_inf_le.1 (hd i j ne))).trans bot_le
  · exact le_inf inf_le_left (le_iSup (fun j => D j ⊓ F j) i)

theorem cover_ext {D : I → B} (h : (⨆ i, D i) = ⊤)
    {a b : B} (e : ∀ i, D i ⊓ a = D i ⊓ b) : a = b := by
  have h' := iSup_congr e
  rwa [← iSup_inf_eq,← iSup_inf_eq,h,top_inf_eq,top_inf_eq] at h'

/-- Mix the local maps at a maximal antichain on which the target is fixed. -/
theorem join_maps (G H : BooleanSimpleGraph B V)
    (h : ∀ p : P, ∃ q ≤ p, ∃ f, MapAt (condition q) G H f) :
    ∃ f, MapAt ⊤ G H f := by
  obtain ⟨C,hC,ht,hd,_⟩ := partition (fun q => ∃ f, MapAt (condition q) G H f) h
  choose f hf using hC
  let d (a : C) := condition a.val
  let m (x i : V) := ⨆ a : C, d a ⊓ f a x i
  have hm (a : C) (x i : V) : d a ⊓ m x i = d a ⊓ f a x i :=
    on_piece hd (fun b => f b x i) a
  have hm₂ (a : C) (x y i j : V) :
      d a ⊓ (m x i ⊓ m y j) = d a ⊓ f a x i ⊓ f a y j := by
    rw [← inf_assoc,hm,inf_right_comm,hm,inf_right_comm]
  refine ⟨m,?_,?_,?_,?_⟩
  · intro x
    apply ht.ge.trans
    apply iSup_le
    intro a
    have h' : d a ≤ ⨆ i, d a ⊓ f a x i := by
      rw [← inf_iSup_eq]
      exact le_inf le_rfl ((hf a).total x)
    exact h'.trans (iSup_mono fun i => le_iSup (fun b => d b ⊓ f b x i) a)
  · intro x i j ne
    rw [top_inf_eq]
    apply cover_ext (D := d) ht
    intro a
    rw [hm₂,inf_bot_eq]
    exact (hf a).unique x i j ne
  · intro x y i ne
    rw [top_inf_eq]
    apply cover_ext (D := d) ht
    intro a
    rw [hm₂,inf_bot_eq]
    exact (hf a).inj x y i ne
  · intro x y i j
    rw [top_inf_eq]
    apply cover_ext (D := d) ht
    intro a
    rw [← inf_assoc,← inf_assoc (d a) _ (H.bit i j),hm₂]
    exact (hf a).signs x y i j

end GlobalCover

/-- First mix the host bits over a maximal antichain. For each guest
a second antichain mixes the embeddings into that one fixed graph. -/
theorem global_single (h : ∀ p : P, MatrixCover V PUnit.{u+1} p) :
    ∃ H : BooleanSimpleGraph B V, ∀ G, ∃ f, MapAt ⊤ G H f := by
  classical
  obtain ⟨C,hC,_,hd,hc⟩ := GlobalCover.partition (fun p : P => MatrixCover V PUnit.{u+1} p)
    (fun p => ⟨p,le_rfl,h p⟩)
  choose A hA using hC
  let bits (x y : V) := ⨆ a : C, condition a.val ⊓ (A a PUnit.unit).bit x y
  let H : BooleanSimpleGraph B V :=
    ⟨bits,fun x y => iSup_congr fun a => congrArg (condition a.val ⊓ ·)
      ((A a PUnit.unit).symm x y),fun x => by
        apply bot_unique
        apply iSup_le
        intro a
        exact inf_le_right.trans_eq ((A a PUnit.unit).loopless x)⟩
  refine ⟨H,?_⟩
  intro G
  apply GlobalCover.join_maps
  intro p
  obtain ⟨a,q,hq,hqa⟩ := hc p
  obtain ⟨r,hr,⟨⟩,f,hf⟩ := hA a G q hqa
  refine ⟨r,hr.trans hq,f,hf.total,hf.unique,hf.inj,?_⟩
  intro x y i j
  have ha : condition a.val ⊓ H.bit i j = condition a.val ⊓ (A a PUnit.unit).bit i j :=
    GlobalCover.on_piece hd (fun b => (A b PUnit.unit).bit i j) a
  let d := condition r ⊓ f x i ⊓ f y j
  have le : d ≤ condition a.val :=
    inf_le_left.trans (inf_le_left.trans (condition_mono (hr.trans hqa)))
  apply (hf.signs x y i j).trans
  simpa only [← inf_assoc,inf_eq_left.2 le] using congrArg (d ⊓ ·) ha.symm

variable {L : V → PSet.{u}}

/-- A total Boolean map gives one family of image names working at every
condition. The coefficients here already form a partition of the whole
algebra at each vertex. -/
theorem MapAt.to_global_named (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {G H : BooleanSimpleGraph B V} {f : V → V → B} (h : MapAt ⊤ G H f) :
    ∃ z : V → N, ∀ p : P, LocalNamedEmbedding L p G H z := by
  classical
  let z (x : V) := mix (f x) (fun i => check (L i))
  have hz (x i : V) : f x i ≤ beq (z x) (check (L i)) := by
    refine mix_at _ _ ?_ i
    intro j k ne
    apply disjoint_iff_inf_le.2
    simpa only [top_inf_eq] using (h.unique x j k ne).le
  have ht (x : V) : (⨆ i, f x i) = ⊤ := top_unique (h.total x)
  have cover₂ (x y : V) {u v : B}
      (he : ∀ i j, f x i ⊓ f y j ⊓ u = f x i ⊓ f y j ⊓ v) : u = v := by
    apply GlobalCover.cover_ext (ht y)
    intro j
    apply GlobalCover.cover_ext (ht x)
    intro i
    rw [← inf_assoc,← inf_assoc]
    exact he i j
  have inj (x y : V) (ne : x ≠ y) : beq (z x) (z y) = ⊥ := by
    apply cover₂ x y
    intro i j
    rw [inf_bot_eq]
    rcases eq_or_ne i j with rfl|neq
    · have e : f x i ⊓ f y i = ⊥ := by simpa only [top_inf_eq] using h.inj x y i ne
      rw [e,bot_inf_eq]
    have step : f x i ⊓ f y j ⊓ beq (z x) (z y) ≤ beq (check (L i)) (z y) :=
      (inf_le_inf (inf_le_left.trans ((hz x i).trans (beq_symm _ _).le)) le_rfl).trans
        (beq_trans _ _ _)
    apply bot_unique
    apply (le_inf step (inf_le_left.trans (inf_le_right.trans (hz y j)))).trans
    apply (beq_trans _ _ _).trans
    rw [check_beq,ite_eq_right (fun e => neq (hl i j e))]
  have signs (x y : V) : G.bit x y = mem (pair (z x) (z y)) (H.readGraph L) := by
    apply cover₂ x y
    intro i j
    rw [graph_at_images hl (inf_le_left.trans (hz x i)) (inf_le_right.trans (hz y j))]
    simpa only [top_inf_eq] using h.signs x y i j
  refine ⟨z,?_⟩
  intro p
  refine ⟨fun x => ?_,fun x y ne => ?_,fun x y => ?_⟩
  · rw [roster_at]
    exact le_top.trans ((h.total x).trans (iSup_mono (hz x)))
  · rw [inj x y ne,compl_bot]
    exact le_top
  · rw [signs]

theorem single_name (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (h : ∃ H : BooleanSimpleGraph B V, ∀ G, ∃ f, MapAt ⊤ G H f) :
    ∃ H : N, UniversalName L H := by
  obtain ⟨H,hH⟩ := h
  refine ⟨H.readGraph L,family_embedding hl H ?_⟩
  intro G
  obtain ⟨f,hf⟩ := hH G
  exact hf.to_global_named hl

#print axioms GlobalCover.partition
#print axioms GlobalCover.join_maps
#print axioms global_single
#print axioms MapAt.to_global_named
#print axioms single_name
end MixedBV
end
