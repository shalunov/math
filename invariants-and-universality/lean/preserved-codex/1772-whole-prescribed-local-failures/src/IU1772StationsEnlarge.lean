import IU1772StationsLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem join (W : Space N) (h : Arithmetic N n t)
    (a : Reach.Bunch N n U X) (b : Reach.Bunch N n U Y) : Reach.Bunch N n U (X ∪ Y) :=
  ⟨W.union a.1 b.1,fun _ k => (mem_union.mp k).elim (fun l => a.2.1 l) (fun l => b.2.1 l),
    h.sum W a.1 b.1 a.2.2 b.2.2⟩

theorem add (W : Space N) (h : Arithmetic N n t) (um : U ∈ N) (xU : x ∈ U)
    (a : Reach.Bunch N n U X) : Reach.Bunch N n U (insert x X) := by
  obtain ⟨D,d,j,k⟩ := h.room
  have high : High n n := fun _ m => larger W (W.down h.idx.1 d) d k h.idx.1 h.reg m
  obtain ⟨O,om,o,os⟩ := digits W h.idx.1 h.reg.1.1 high d
  exact Reach.bunch_step W om o h.idx os a (W.down um xU) xU

def enlarged (U X i f z : ZFSet.{u}) :=
  insert f (insert z (((X ∪ past U i f) ∪ i) ∪ z))

theorem enlarge (W : Space N) (h : Arithmetic N n t) (um : U ∈ N) (tu : t ⊆ U)
    (x : Reach.Bunch N n U X) (it : i ∈ t) (fu : f ∈ U)
    (b : Below N (past U i f) n) (zt : z ∈ t) :
    Reach.Bunch N n U (enlarged U X i f z) := by
  have stage (k) (kt : k ∈ t) : Reach.Bunch N n U k :=
    ⟨W.down h.tm kt,fun _ l => tu (h.rt.1.1.1 _ kt _ l),h.bound k kt⟩
  have q : Reach.Bunch N n U (past U i f) :=
    ⟨past_mem W um (W.down h.tm it) (W.down um fu),fun _ l => (mem_sep.mp l).1,b⟩
  exact add W h um fu (add W h um (tu zt)
    (join W h (join W h (join W h x q) (stage _ it)) (stage _ zt)))

theorem remembers (ot : OrdinalSet t) (l : Governed i U f (Station N n t U R X T j))
    (zt : z ∈ t) (face : Face t (past U i f) z) (p : enlarged U X i f z ⊆ Y) :
    X ⊆ Y ∧ (¬LimitIndex i → Follows U t i f Y) := by
  have d := fun {x} (k : x ∈ (((X ∪ past U i f) ∪ i) ∪ z)) =>
    p (mem_insert_of_mem _ (mem_insert_of_mem _ k))
  have u := fun {x} (k : x ∈ X ∪ past U i f) =>
    d (mem_union.mpr (.inl (mem_union.mpr (.inl k))))
  refine ⟨fun _ k => u (mem_union.mpr (.inl k)),fun m =>
    ⟨fun _ a b => u (mem_union.mpr (.inr (mem_sep.mpr ⟨a,b⟩))),.inr
      ⟨m,p (mem_insert _ _),fun _ k => d (mem_union.mpr (.inl (mem_union.mpr (.inr k)))),?_⟩⟩⟩
  intro k ki a au q x xt w
  rcases trace_le ot face zt ki au q (l.2 _ ki _ q).1 xt w with v|v
  · exact d (mem_union.mpr (.inr v))
  subst x
  exact p (mem_insert_of_mem _ (mem_insert _ _))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end
