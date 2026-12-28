import IU1712Masks
/-! Flatten an arbitrary internal roster and restrict its Boolean matrix uniformly, including empty slots. -/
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

variable {s : Slots J K} {N F : ZFSet.{u}}

theorem flatten (U : Space N) (hk : K ∈ N) (hl : Base ∈ N) (hf : F ∈ N)
    (h : Code.Family m N omega Base K F) :
    ∃ D ∈ N, Bounds N (prod K Base) Base D ∧
      ∀ j ∈ K, ∀ H, pair j H ∈ F → ∀ x ∈ Base, ∀ y ∈ Base,
        pair (pair j x) y ∈ D ↔ pair x y ∈ H := by
  have hv := (two hl hf).cons hk
  obtain ⟨D,hd,_,t⟩ := cutPairs U (U.prod hk hl) hl hv
    (d := fun u y => ∃ j ∈ K, ∃ x ∈ Base, u = pair j x ∧ ∃ H ∈ N, pair j H ∈ F ∧ pair x y ∈ H)
    (Test.someIn U (parameter hv 0).up.up (Test.someIn U (parameter hv 1).up.up.up
      ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up.up).and
        (Test.ex ((Test.edge U Slot.new.up.up Slot.new (parameter hv 2).up.up.up.up.up).and
          (Test.edge U Slot.new.up Slot.new.up.up.up Slot.new))))))
  have read (j x y : ZFSet.{u}) (hj : j ∈ K) (hx : x ∈ Base) (hy : y ∈ Base) :
      pair (pair j x) y ∈ D ↔ ∃ H ∈ N, pair j H ∈ F ∧ pair x y ∈ H := by
    rw [t]
    constructor
    · rintro ⟨_,_,a,_,b,_,e,q⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact q
    exact fun q => ⟨pair_mem_prod.mpr ⟨hj,hx⟩,hy,_,hj,_,hx,rfl,q⟩
  have get (j : ZFSet.{u}) (hj : j ∈ K) (H : ZFSet.{u}) (jh : pair j H ∈ F)
      (x : ZFSet.{u}) (hx : x ∈ Base) (y : ZFSet.{u}) (hy : y ∈ Base) :
      pair (pair j x) y ∈ D ↔ pair x y ∈ H := by
    have hH := (family_entry h jh).2.1
    rw [read _ _ _ hj hx hy]
    constructor
    · rintro ⟨A,ha,ja,e⟩
      exact h.2 _ hj _ ha _ hH ja jh ▸ e
    exact fun e => ⟨_,hH,jh,e⟩
  refine ⟨D,hd,?_,get⟩
  intro u hu
  obtain ⟨j,hj,x,hx,rfl⟩ := mem_prod.mp hu
  by_cases e : ∃ H, pair j H ∈ F
  · obtain ⟨H,jh⟩ := e
    obtain ⟨a,ha,R,hr,q,k⟩ := (family_entry h jh).2.2.2.1 x hx
    exact ⟨_,ha,_,hr,q,fun y hy f => k _ hy ((get _ hj _ jh _ hx _ hy).mp f)⟩
  obtain ⟨R,hr,_,r⟩ := cutPairs U hl hl hv
    (d := fun a _ => a ≠ a) (Test.eq Slot.new.up Slot.new.up).not
  refine ⟨x,hx,_,hr,fun a _ b _ _ _ _ _ k => (((r _ _).mp k).2.2 rfl).elim,?_⟩
  intro y hy edge
  obtain ⟨H,_,jh,_⟩ := (read _ _ _ hj hx hy).mp edge
  exact (e ⟨_,jh⟩).elim

include b in
theorem cone (hx : X ∈ S.M) (s : Slots I X) (p : P) :
    Incidence S s (fun _ => condition p) := by
  have U := ground_space S.forcing b
  have hv := two (S.down S.carrier_mem (S.code.tag_mem p)) S.order_mem
  obtain ⟨T,ht,t⟩ := select U S.carrier_mem hv
    (Test.edge U input (parameter hv 0) (parameter hv 1))
  have v := (two S.carrier_mem S.order_mem).cons ht
  obtain ⟨D,hd,_,d⟩ := cutPairs U hx S.carrier_mem v
    (d := fun _ z => ∀ t ∈ pc, pair t z ∈ S.code.orderCode →
      ∃ a ∈ T, pair a t ∈ S.code.orderCode)
    (Test.every U (parameter v 1).up.up
      ((Test.edge U Slot.new Slot.new.up (parameter v 2).up.up.up).imp
        (Test.someIn U (parameter v 0).up.up.up
          (Test.edge U Slot.new Slot.new.up (parameter v 2).up.up.up.up))))
  refine ⟨D,hd,fun i q => ?_⟩
  rw [d,and_iff_right (s.mem i),and_iff_right (S.code.tag_mem q)]
  constructor
  · intro k
    apply Stage.dense_le
    intro a ha
    obtain ⟨z,hz,za⟩ := k _ (S.code.tag_mem a) ((S.code.pair_iff _ _).mpr ha)
    obtain ⟨c,rfl⟩ := (indices S).onto _ ((t _).mp hz).1
    exact ⟨c,(S.code.pair_iff _ _).mp za,condition_mono ((S.code.pair_iff _ _).mp ((t _).mp hz).2)⟩
  intro k z hz zq
  obtain ⟨a,rfl⟩ := (indices S).onto _ hz
  obtain ⟨c,hc,cp⟩ := (lower_mem_double (principalDown P p) q).mp
    ((condition_le_iff _ _).mp k) a ((S.code.pair_iff _ _).mp zq)
  exact ⟨_,(t _).mpr ⟨S.code.tag_mem c,(S.code.pair_iff _ _).mpr cp⟩,(S.code.pair_iff _ _).mpr hc⟩

theorem shrink {f h : Vtx → Alg} (e : ∀ y, h y ≤ f y) (a : RowSmall f) : RowSmall h := by
  intro p
  obtain ⟨q,s,k,l,u,o,t⟩ := a p
  exact ⟨q,s,k,l,u,o,fun y => (inf_le_inf le_rfl (e y)).trans (t y)⟩

variable {f : (J × DeltaCount.Stage r) → DeltaCount.Stage r → PosetRO P}

def clean (f : J × Vtx → Vtx → Alg) (i : J) : Matrix where
  bit x y := if x = y then ⊥ else f (i,x) y ⊓ f (i,y) x
  symm _ _ := if_congr eq_comm rfl (inf_comm _ _)
  loopless _ := ite_eq_left rfl

theorem cleanCap (l : Levels r) (h : ∀ x, RowSmall (f x)) (i : J) :
    Capped l (clean f i) := by
  apply (capped_iff _ _).mpr
  intro x
  apply shrink _ (h (i,x))
  intro y
  simp only [clean]
  split
  · exact bot_le
  · exact inf_le_left

end IU1712.Stock
end
