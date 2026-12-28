import IU1712BoundDecision
/-! A common Boolean restriction for all rows, with small ports reindexed at true initial ordinals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

variable {s : Slots I X} {f t : I → DeltaCount.Stage r → PosetRO P}
  {w : I → (DeltaCount.Stage r × DeltaCount.Stage r) → PosetRO P}

def RowSmall (f : Vtx → Alg) : Prop :=
  ∀ p : P, ∃ q ≤ p, ∃ k < r, ∃ u : k.ord.ToType → Vtx → Alg,
    (∀ i y z, y ≠ z → Disjoint (u i y) (u i z)) ∧
    ∀ y, condition q ⊓ f y ≤ ⨆ i, u i y

theorem smaller (a : Vtx) : #{i // i < a} < r := by
  have e := Ordinal.typein_lt_type (α := Vtx) (· < ·) a
  rw [Ordinal.type_toType] at e
  exact Cardinal.lt_ord.mp e

theorem rowsSmall (hr : 0 < r) {d : Alg} (ok : ∀ a c, Rules f t w a c → d ⊓ a ≤ c) (x : I) :
    RowSmall (fun y => d ⊓ f x y) := by
  intro p
  by_cases h : ∃ q ≤ p, condition q ≤ d
  · obtain ⟨q,hq,k⟩ := h
    obtain ⟨v,hv,a,hv'⟩ := condition_choose ((le_inf k le_top).trans
      (ok _ _ (.inl ⟨x,rfl,rfl⟩)))
    let n := #{i // i < a}
    obtain ⟨e⟩ : Nonempty (n.ord.ToType ≃ {i // i < a}) := Cardinal.eq.mp (mk_ord_toType n)
    let u (j : n.ord.ToType) (y : Vtx) := d ⊓ w x (y,(e j).val)
    refine ⟨v,hv.trans hq,n,smaller a,u,?_,?_⟩
    · intro j y z ne
      rw [disjoint_iff]
      apply bot_unique
      exact (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))).trans
          (ok _ _ (.inr (.inl ⟨x,y,z,(e j).val,ne,rfl,rfl⟩)))
    intro y
    have a' := ok _ _ (.inr (.inr ⟨x,a,y,rfl,rfl⟩))
    have le : condition v ⊓ (d ⊓ f x y) ≤ d ⊓ ⨆ i : {i // i < a}, w x (y,i.val) :=
      le_inf (inf_le_right.trans inf_le_left)
        ((le_inf (inf_le_right.trans inf_le_left)
          (le_inf (inf_le_left.trans hv') (inf_le_right.trans inf_le_right))).trans a')
    rw [inf_iSup_eq] at le
    apply le.trans
    refine iSup_le fun i => le_iSup_of_le (e.symm i) ?_
    simp only [u,e.apply_symm_apply,le_refl]
  refine ⟨p,le_rfl,0,hr,fun _ _ => ⊥,fun _ _ _ _ => disjoint_bot_left,?_⟩
  intro y
  have k := le_compl_iff_disjoint_right.mp (avoid.mpr
    (show ∀ q ≤ p, ¬ condition q ≤ d from fun q e a => h ⟨q,e,a⟩))
  rw [← inf_assoc,k.eq_bot,bot_inf_eq]
  exact bot_le

include b ac in
theorem commonMask (hr : 0 < r) {D : ZFSet.{u}} (hx : X ∈ S.M) (hl : Base ∈ S.M)
    (hd : D ∈ Ext) (h : Bounds Ext X Base D) (d : Bits S s (ordSlots r.ord) f)
    (read : ∀ i j, pair (s.key i) (lab j) ∈ D ↔ (S.generic g).point.sees (f i j)) :
    ∃ p, S.iso p ∈ G ∧ ∀ x, RowSmall (fun y => condition p ⊓ f x y) := by
  obtain ⟨T,ht,W,hw,rows⟩ := boundRows b ac g hx hl hd h
  obtain ⟨t,u,rt⟩ := relation b g hx hl s (ordSlots _) ht
  obtain ⟨w,v,rw'⟩ := relation b g hx ((ground_space S.forcing b).prod hl hl)
    s (duo (ordSlots _) (ordSlots _)) hw
  let V := (S.generic g).point
  have holds : ∀ a c, Rules f t w a c → V.sees a → V.sees c := by
    rintro _ _ (⟨x,rfl,rfl⟩|⟨x,y,z,i,ne,rfl,rfl⟩|⟨x,a,y,rfl,rfl⟩) see
    · obtain ⟨a,ha,ax⟩ := (rows _ (s.mem x)).1
      obtain ⟨i,rfl⟩ := (ordSlots _).onto _ ha
      exact V.up (le_iSup _ i) ((rt _ _).mp ax)
    · exact (ne (listed_inj _ ((rows _ (s.mem x)).2.1 _ (listed _ y) _ (listed _ z)
        _ (listed _ i) ((rw' x (y,i)).mpr (V.up inf_le_left see))
          ((rw' x (z,i)).mpr (V.up inf_le_right see))))).elim
    · obtain ⟨i,hi,k,_⟩ := (rows _ (s.mem x)).2.2 _ (listed _ a) ((rt x a).mpr
        (V.up inf_le_left see)) _ (listed _ y) ((read x y).mpr (V.up inf_le_right see))
      obtain ⟨j,rfl⟩ := (ordSlots _).onto _ (subOrd (listed _ a) hi)
      exact V.up (le_iSup _ (⟨j,(listed_lt _).mp hi⟩ : {i // i < a})) ((rw' x (y,j)).mp k)
  obtain ⟨p,hp,j⟩ := decide_all g (boundDecision b hx hl d u v) holds
  exact ⟨p,hp,rowsSmall hr j⟩

end IU1712.Stock
end
