import IU1712Packed
/-! Uniform coefficient tables for the two actual decoded map names, including every ground argument used by Supported. -/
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

include b in
theorem checkedRows (s : Slots I X) (hx : X ∈ S.M) (v : I → PSet.{u})
    (key : ∀ i, s.key i = ZFSet.mk (v i)) {e : ZFSet.{u}} (he : e ∈ S.M) :
    Incidence S s (fun i => Name.mem (Name.check (v i)) (S.decode e)) := by
  let P₀ := S.forcing
  have B := b.basic.checkFragment P₀
  obtain ⟨F,hf,k⟩ := checkGraph P₀ B hx
  have good := CheckFormula.correct P₀ B.toGroundBase k.1
  have each := (CheckFormula.entry P₀ good (CheckFormula.canonical P₀ B.toGroundBase k)).2.2
  have U := ground_space P₀ b
  let d (z : ZFSet.{u}) := ∃ x ∈ S.M, ∃ p ∈ S.M, z = pair x p ∧
    ∃ w ∈ S.M, pair x w ∈ F ∧ DecisionFormula.Member S.M pc S.code.orderCode p w e
  have form : Defin S.M (Param S.M) d :=
    Defin.ex (Defin.ex (Defin.conj (Defin.pairIs (More.old More.new) More.new
      (More.old (More.old Param.arg))) (Defin.ex (Defin.conj
        (Defin.edge (More.old (More.old More.new)) More.new
          (More.old (More.old (More.old (Param.const hf)))))
        (Defin.fm (More.old (More.old (More.old (Param.const S.carrier_mem))))
          (More.old (More.old (More.old (Param.const S.order_mem)))) (More.old More.new)
          More.new (More.old (More.old (More.old (Param.const he)))))))))
  obtain ⟨D,hd,f⟩ := cut P₀ b (U.prod hx S.carrier_mem) form
  refine ⟨D,hd,?_⟩
  intro i p
  have z := each _ (s.mem i)
  have inside := (CheckFormula.entry P₀ good z).2.1
  have eq : Name.beq (S.decode (checkName P₀ (s.key i))) (Name.check (v i)) = ⊤ := by
    rw [key]
    exact S.decode_check (v i)
  have item : Name.mem (S.decode (checkName P₀ (s.key i))) (S.decode e) =
      Name.mem (Name.check (v i)) (S.decode e) := by
    apply le_antisymm
    · simpa only [eq,top_inf_eq] using
        Name.mem_congr_item (S.decode (checkName P₀ (s.key i))) (Name.check (v i)) (S.decode e)
    · simpa only [Name.beq_symm (Name.check (v i)) _,eq,top_inf_eq] using
        Name.mem_congr_item (Name.check (v i)) (S.decode (checkName P₀ (s.key i))) (S.decode e)
  change pair (s.key i) (pt p) ∈ D ↔ condition p ≤ Name.mem (Name.check (v i)) (S.decode e)
  rw [f,and_iff_right (pair_mem_prod.mpr ⟨s.mem i,S.code.tag_mem p⟩),← item,S.mem_step_iff,
    ← DecisionFormula.member_iff S.forcing (b.basic.eqFragment S.forcing) (S.iso p) inside he]
  constructor
  · rintro ⟨x,_,q,_,a,w,_,xw,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    rwa [← (CheckFormula.entry P₀ good xw).1]
  · exact fun h => ⟨_,S.down hx (s.mem i),_,S.down S.carrier_mem (S.code.tag_mem p),
      rfl,_,inside,z,h⟩

include b in
theorem actualRows (hl : Base ∈ S.M) {e : ZFSet.{u}} (he : e ∈ S.M) :
    Square S r (rowsOf r (S.decode e)) := by
  let u (i : Vtx × Vtx) := groundPair (ordLabel r.ord i.1) (ordLabel r.ord i.2)
  have h := checkedRows b (duo (ordSlots r.ord) (ordSlots r.ord))
    ((ground_space S.forcing b).prod hl hl) u (fun _ => rfl) he
  simp only [u,Name.check_groundPair] at h
  exact h

include b in
theorem actualSquares (hl : Base ∈ S.M) {e : ZFSet.{u}} (he : e ∈ S.M) :
    Bits S (duo (ordSlots r.ord) (ordSlots r.ord)) (duo (ordSlots r.ord) (ordSlots r.ord))
      (fun a c => squareRows (S.decode e) a.1 a.2 c.1 c.2) := by
  let u (i : Vtx × Vtx) := groundPair (ordLabel r.ord i.1) (ordLabel r.ord i.2)
  let q := duo (ordSlots r.ord) (ordSlots r.ord)
  have U := ground_space S.forcing b
  have h := checkedRows b (duo q q) (U.prod (U.prod hl hl) (U.prod hl hl))
    (fun z => groundPair (u z.1) (u z.2)) (fun _ => rfl) he
  simp only [u,Name.check_groundPair] at h
  exact h

end IU1712.Stock
end
