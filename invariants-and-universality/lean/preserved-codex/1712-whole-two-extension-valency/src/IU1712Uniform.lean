import IU1712Normal
/-! Actual hereditary names chosen before the generic, with the same table at every supplied filter. -/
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

variable {s : Slots I X} {a : I → PosetRO P}

include b in
theorem uniform (hx : X ∈ S.M) (h : Incidence S s a) :
    ∃ n : Raw, ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G),
      n.get G ⊆ X ∧ ∀ i, s.key i ∈ n.get G ↔ (S.generic g).point.sees (a i) := by
  obtain ⟨D,hd,d⟩ := h
  have B := b.basic.checkFragment S.forcing
  obtain ⟨F,hf,k⟩ := checkGraph S.forcing B hx
  have good := CheckFormula.correct S.forcing B.toGroundBase k.1
  have each := (CheckFormula.entry S.forcing good
    (CheckFormula.canonical S.forcing B.toGroundBase k)).2.2
  have U := ground_space S.forcing b
  have args := (two hf hd).cons hx
  obtain ⟨T,ht,sub,t⟩ := cutPairs U (B.sUnion (B.sUnion hf)) S.carrier_mem args
    (d := fun y p => ∃ x ∈ X, pair x y ∈ F ∧ pair x p ∈ D)
    (Test.someIn U (parameter args 0).up.up
      ((Test.edge U Slot.new Slot.new.up.up (parameter args 1).up.up.up).and
        (Test.edge U Slot.new Slot.new.up (parameter args 2).up.up.up)))
  have entry {y p : ZFSet.{u}} (h : pair y p ∈ T) :
      ∃ x ∈ X, y = checkName S.forcing x ∧ pair x p ∈ D := by
    obtain ⟨_,_,x,hx',e,q⟩ := (t _ _).mp h
    exact ⟨_,hx',(CheckFormula.entry S.forcing good e).1,q⟩
  have hered : HereditaryName S.forcing T := by
    apply (hereditaryName_iff _ _).mpr
    intro z hz
    obtain ⟨y,_,p,hp,rfl⟩ := mem_prod.mp (sub hz)
    obtain ⟨x,_,rfl,_⟩ := entry hz
    exact ⟨_,⟨p,hp⟩,rfl,hereditary_checkName S.forcing x⟩
  refine ⟨⟨T,ht,hered⟩,?_⟩
  intro G g
  have read (z : ZFSet.{u}) : z ∈ val S.forcing G T ↔
      z ∈ X ∧ ∃ p, S.iso p ∈ G ∧ pair z (pt p) ∈ D := by
    rw [mem_val]
    constructor
    · rintro ⟨y,p,e,hp,rfl⟩
      obtain ⟨x,xX,rfl,xp⟩ := entry e
      obtain ⟨i,rfl⟩ := S.iso.surjective p
      rw [val_checkName _ _ g.nonempty]
      exact ⟨xX,_,hp,xp⟩
    rintro ⟨xX,p,hp,zp⟩
    have check := each _ xX
    have cc : checkName S.forcing z ∈ ⋃₀ ⋃₀ F := mem_sUnion.mpr
      ⟨{z,checkName S.forcing z},mem_sUnion.mpr ⟨_,check,mem_pair.mpr (.inr rfl)⟩,
        mem_pair.mpr (.inr rfl)⟩
    exact ⟨_,S.iso p,(t _ _).mpr ⟨cc,S.code.tag_mem p,z,xX,check,zp⟩,hp,
      (val_checkName _ _ g.nonempty _).symm⟩
  refine ⟨fun z hz => ((read z).mp hz).1,fun i => (read _).trans ?_⟩
  rw [and_iff_right (s.mem i)]
  exact exists_congr fun p => and_congr_right fun _ => d i p

include b in
theorem traceRaw (hl : Base ∈ S.M) {f : Vtx → Vtx → Alg} (h : Square S r f) :
    ∃ n : Raw, ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G),
      n.get G = traceSet g r f := by
  obtain ⟨n,u⟩ := uniform b ((ground_space S.forcing b).prod hl hl) h
  refine ⟨n,?_⟩
  intro G g
  obtain ⟨sub,d⟩ := u g
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨⟨i,j⟩,rfl⟩ := (duo (ordSlots _) (ordSlots _)).onto _ (sub hz)
    exact (traceSet_trace g _ i j).mpr ((d (i,j)).mp hz)
  · intro hz
    obtain ⟨⟨⟨i,j⟩,v⟩,rfl⟩ := ZFSet.mem_range.mp hz
    exact (d (i,j)).mpr v

end IU1712.Stock
end
