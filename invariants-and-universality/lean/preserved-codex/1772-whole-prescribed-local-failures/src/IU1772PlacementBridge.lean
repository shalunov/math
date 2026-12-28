import IU1772PlacementStations
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem wire_eq (W : Space M) (pm : U ∈ M) (qm : Y ∈ M)
    (s : C ⊆ prod U Y) (p : ∀ a ∈ X, ∀ b ∈ U, pair (pair j C) (pair a b) ∈ R ↔ pair a b ∈ H) :
    wire M X C R j = pull M X C H := by
  apply ZFSet.ext
  intro x
  constructor
  · intro m
    obtain ⟨a,h,b,l,rfl,v⟩ := mem_pairSep.mp m
    obtain ⟨b,k,f,r,rfl⟩ := mem_prod.mp (s l)
    exact rel_pair.mpr ⟨h,l,split_iff.mpr
      ⟨W.down pm k,W.down qm r,(p _ h _ k).mp (split_iff.mp v).2.2⟩⟩
  intro m
  obtain ⟨a,h,b,l,rfl,v⟩ := mem_pairSep.mp m
  obtain ⟨b,k,f,r,rfl⟩ := mem_prod.mp (s l)
  exact rel_pair.mpr ⟨h,l,split_iff.mpr
    ⟨W.down pm k,W.down qm r,(p _ h _ k).mpr (split_iff.mp v).2.2⟩⟩

def baseFilter (P Q : InternalForcing M) (G : Set Q.Conditions) : Set P.Conditions :=
  {a | ∃ r ∈ G, ∃ f, r.val = pair a.val f}

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁

theorem base_generic {im : i ∈ M} (s : i ⊆ e) (oi : OrdinalSet i)
    {G : Set (Prefix.stage d₁ im).Conditions} (h : Generic (Prefix.stage d₁ im) G) :
    Generic P (baseFilter P (Prefix.stage d₁ im) G) := by
  let Q := Prefix.stage d₁ im
  have W := d₁.space
  have part (r : Q.Conditions) {a f} (e : r.val = pair a f) :
      pair a f ∈ Q.carrier := e ▸ r.property
  have changeBase {a f b} (q : pair a f ∈ Q.carrier) (p : b ∈ P.carrier)
      (l : pair b a ∈ P.orderCode) : pair b f ∈ Q.carrier ∧
        pair (pair b f) (pair a f) ∈ Q.orderCode := by
    obtain ⟨_,hf,m,_⟩ := (stage_iff d₁ im s).mp q
    have x := assemble d₁ s oi p hf m
      (fun _ _ _ _ u _ _ v => ⟨_,_,q,l,fun _ k => k,u,v⟩)
    exact ⟨x,(stage_order d₁ x q).mpr ⟨l,fun _ k => k⟩⟩
  constructor
  · obtain ⟨p,k⟩ := h.nonempty
    obtain ⟨a,ha,f,_,eq⟩ := mem_prod.mp (bounded d₁ p.property)
    exact ⟨⟨a,ha⟩,p,k,f,eq⟩
  · rintro a b ⟨v,hv,f,ev⟩ ⟨w,hw,g,ew⟩
    obtain ⟨r,hr,l,k⟩ := h.directed hv hw
    obtain ⟨c,hc,u,_,eq⟩ := mem_prod.mp (bounded d₁ r.property)
    unfold InternalForcing.le at l k
    rw [eq,ev] at l
    rw [eq,ew] at k
    exact ⟨⟨_,hc⟩,⟨r,hr,u,eq⟩,((stage_order d₁ (part r eq) (part v ev)).mp l).1,
      ((stage_order d₁ (part r eq) (part w ew)).mp k).1⟩
  · rintro a b ⟨v,hv,f,ev⟩ le
    have u := (pair_mem_prod.mp (bounded d₁ (part v ev))).2
    have m := empty_mem W im
    have y := small_sub W d₁.nm (short_iff.mp u).2.2 m (fun _ k => (notMem_empty _ k).elim)
    have z := (stage_iff (a := b.val) (f := ∅) d₁ im s).mpr
      ⟨b.property,short_iff.mpr ⟨fun _ k => (notMem_empty _ k).elim,m,y⟩,
        fun _ k => (notMem_empty _ k).elim,fun _ _ _ _ _ _ k => (notMem_empty _ k).elim⟩
    refine ⟨⟨_,z⟩,h.upward hv ?_,∅,rfl⟩
    unfold InternalForcing.le
    rw [ev]
    exact (stage_order d₁ (part v ev) z).mpr ⟨le,fun _ k => (notMem_empty _ k).elim⟩
  intro D dm sub dense
  have v := two dm im
  obtain ⟨Y,ym,k⟩ := select W Q.carrier_mem v
    (splitTest W input (fun _ x _ => x ∈ D) (Test.mem Slot.new.up (parameter v 0).up.up))
  have den (p : Q.Conditions) : ∃ q, Q.le q p ∧ q.val ∈ Y := by
    obtain ⟨a,ha,f,u,eq⟩ := mem_prod.mp (bounded d₁ p.property)
    obtain ⟨b,lb,m⟩ := dense ⟨_,ha⟩
    obtain ⟨r,l⟩ := changeBase (part p eq) b.property lb
    refine ⟨⟨_,r⟩,?_,(k _).mpr ⟨r,split_iff.mpr
      ⟨P.down P.carrier_mem b.property,W.down (short_ground d₁) u,m⟩⟩⟩
    unfold InternalForcing.le
    rw [eq]
    exact l
  obtain ⟨p,hp,r⟩ := h.meets ym (fun _ m => ((k _).mp m).1) den
  obtain ⟨a,_,f,_,eq,m⟩ := ((k _).mp r).2
  exact ⟨⟨_,sub m⟩,⟨p,hp,f,eq⟩,m⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
