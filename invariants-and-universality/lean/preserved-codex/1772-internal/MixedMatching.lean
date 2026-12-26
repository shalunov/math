import MixedOne
/-! A matching witnessing the reverse valency inequality is mixed
into one internal relation for each pair of matched vertices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {a b : PosetRO P}
variable {U D T H E x y z w R : Name (PosetRO P)}


theorem Back.sub {U' D' T' H' R' : N} (h : Back a U D x T H y R)
    (le : b ≤ a) (u : b ≤ beq U U') (d : b ≤ beq D D')
    (t : b ≤ beq T T') (k : b ≤ beq H H') (e : b ≤ beq R R') :
    Back b U' D' x T' H' y R' := by
  constructor
  · intro c hc s v s' v' hs hv
    exact h.1 _ (hc.trans le) s v s' v'
      (transport (same _ _) (flipEq (hc.trans e)) hs)
      (transport (same _ _) (flipEq (hc.trans e)) hv)
  · intro z
    have sub : b ⊓ adjacent T' H' y z ≤ a ⊓ adjacent T H y z :=
      le_inf (inf_le_left.trans le)
        (le_inf (transport (same _ _) (flipEq (inf_le_left.trans t))
          (inf_le_right.trans inf_le_left)) (transport (same _ _) (flipEq (inf_le_left.trans k))
          (inf_le_right.trans inf_le_right)))
    refine casesOnJoin (sub.trans (h.2 z)) fun w c hc hw => le_iSup_of_le w ?_
    have p := hc.trans inf_le_left
    exact le_inf (le_inf (transport (same _ _) (p.trans u) (hw.trans
      (inf_le_left.trans inf_le_left))) (transport (same _ _) (p.trans d)
        (hw.trans (inf_le_left.trans inf_le_right))))
      (transport (same _ _) (p.trans e) (hw.trans inf_le_right))

theorem Back.join {I : Type*} {v : I → B} (h : a ≤ ⨆ i, v i)
    (ok : ∀ i, Back (v i) U D x T H y R) : Back a U D x T H y R := by
  constructor
  · intro c hc s t s' t' hs ht
    have step (i : I) (b : B) (hb : b ≤ c) (hi : b ≤ v i) :
        b ≤ beq s s' ↔ b ≤ beq t t' :=
      (ok i).1 _ hi _ _ _ _ (hb.trans hs) (hb.trans ht)
    exact ⟨fun p => casesOnJoin (hc.trans h) fun i d hd hi => (step i d hd hi).mp (hd.trans p),
      fun p => casesOnJoin (hc.trans h) fun i d hd hi => (step i d hd hi).mpr (hd.trans p)⟩
  · intro z
    exact casesOnJoin (inf_le_left.trans h) fun i b hb hi =>
      (le_inf hi (hb.trans inf_le_right)).trans ((ok i).2 z)

theorem truth_back (h : a ≤ truth m U D T H E) (hx : a ≤ mem (pair x y) E) (val : m.val) :
    ∃ R, Back a U D x T H y R := by
  let I := {p : B × N // Back p.1 U D x T H y p.2}
  let v : I → B := fun p => p.val.1
  have cover : a ≤ ⨆ i, v i := by
    refine casesOnJoin h fun e b hb he => ?_
    have e₁ := transport (same _ _) (he.trans e.eq) (hb.trans hx)
    refine pieces e.valid.1 e.support (he.trans e.sub) e₁ fun i j t ht p => ?_
    have sub := ht.trans he
    obtain ⟨A,hA⟩ := piece_back p (sub.trans e.sub) e.valid.2.2 val
    have hr := hA.sub le_rfl (flipEq (sub.trans e.src)) (flipEq (sub.trans e.sourceEdges))
      (flipEq (sub.trans e.dst)) (flipEq (sub.trans e.targetEdges)) (same _ _)
    exact le_iSup_of_le (⟨(t,A),hr⟩ : I) le_rfl
  obtain ⟨J',mask,idx,apart,full,hidx⟩ := refine_cover v cover
  let fam : J' → N := fun j => (idx j).val.2
  exact ⟨mix mask fam,Back.join full fun j => (idx j).property.sub (hidx j)
    (same _ _) (same _ _) (same _ _) (same _ _) (flipEq (mix_at mask fam apart j))⟩

theorem selectImage (x T E : N) (h : a ≤ ⨆ y, mem y T ⊓ mem (pair x y) E) :
    ∃ y, a ≤ mem y T ∧ a ≤ mem (pair x y) E := by
  obtain ⟨y,hy⟩ := selectOne (fun y => mem y T ⊓ mem (pair x y) E)
    (fun v w b hb ev => le_inf
      (transport (flipEq ev) (same _ _) (hb.trans inf_le_left))
      (transport (pair_congr (same _ _) (flipEq ev)) (same _ _) (hb.trans inf_le_right)))
  have ok := h.trans hy
  exact ⟨y,ok.trans inf_le_left,ok.trans inf_le_right⟩

theorem Back.pick (h : Back a U D x T H y R) (hz : a ≤ adjacent T H y z) :
    ∃ w, a ≤ adjacent U D x w ∧ a ≤ mem (pair z w) R := by
  obtain ⟨w,hw⟩ := selectOne (fun w => adjacent U D x w ⊓ mem (pair z w) R)
    (fun i j b hb ei => le_inf (le_inf
      (transport (flipEq ei) (same _ _) (hb.trans (inf_le_left.trans inf_le_left)))
      (transport (pair_congr (same _ _) (flipEq ei)) (same _ _)
        (hb.trans (inf_le_left.trans inf_le_right))))
      (transport (pair_congr (same _ _) (flipEq ei)) (same _ _) (hb.trans inf_le_right)))
  have t := (le_inf le_rfl hz).trans (h.2 z)
  have ok := t.trans hw
  exact ⟨w,ok.trans inf_le_left,ok.trans inf_le_right⟩
end MixedBV.Internal
end
