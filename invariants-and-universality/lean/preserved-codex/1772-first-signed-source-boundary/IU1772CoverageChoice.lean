import IU1772CoverageSettle
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Genericity of the actual earlier filter isolates a cone of failure
if the simultaneous test cannot be met there. -/

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y) (hk : K ∈ M) (hv : V ∈ M)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "F₀" => request M t C₀ K
local notation "H₀" => host M t C₀
local notation "U₀" => lifted W P Q₀ n t V
local notation "s₀" => stageInput W P Q₀ hn ht hk hv

theorem settled_mono {s r : (A₀).Conditions} (le : (A₀).le s r)
    (h : Settled M C₀ O₀ F₀ t ∅ x g r.val) :
    Settled M C₀ O₀ F₀ t ∅ x g s.val := by
  obtain ⟨p,hp,a,f,hf,er⟩ := decompose W P hn ht hy r.property
  obtain ⟨q,hq,b,k,hl,es⟩ := decompose W P hn ht hy s.property
  have m : pair p (pair a f) ∈ C₀ := pair_mem_prod.mpr ⟨hp,hf⟩
  have u : pair q (pair b k) ∈ C₀ := pair_mem_prod.mpr ⟨hq,hl⟩
  have step : pair (pair q (pair b k)) (pair p (pair a f)) ∈ O₀ := by
    rw [← er,← es]
    exact le
  have l := (restrict_graph W P hn ht hy u m step).1
  have dec : Decides C₀ O₀ F₀ t ∅ x s.val g :=
    fun y hy' w hw e => decided_mono le (h.2 y hy' w hw e)
  rw [er] at h
  rw [es] at dec ⊢
  exact (settled_iff W P hn ht hy u).mpr
    ⟨fun y hy' w hw e => l (((settled_iff W P hn ht hy m).mp h).1 y hy' w hw e),dec⟩

theorem settle_or_fail (hF : F₀ ∈ M) (hg : g ∈ M) (hx : x ∈ t)
    {G : Set (A₀).Conditions} (hG : Generic A₀ G) {r : (A₀).Conditions} (hr : r ∈ G) :
    ∃ s ∈ G, (A₀).le s r ∧
      (Settled M C₀ O₀ F₀ t ∅ x g s.val ∨
        ∀ u : (A₀).Conditions, (A₀).le u s → ¬ Settled M C₀ O₀ F₀ t ∅ x g u.val) := by
  let D := settlements M C₀ O₀ F₀ t ∅ g
  have hm : D ∈ M := settlements_mem W (A₀).carrier_mem (A₀).order_mem hF ht (empty_mem W ht) hg
  by_cases k : ∃ p ∈ G, pair x p.val ∈ D
  · obtain ⟨p,hp,h⟩ := k
    obtain ⟨s,hs,l,e⟩ := hG.directed hr hp
    exact ⟨s,hs,l,.inl (settled_mono W P hn ht hy e (rel_pair.mp h).2.2)⟩
  obtain ⟨p,hp,h⟩ := (neg_read W hG hm (W.down ht hx)).mpr k
  obtain ⟨s,hs,l,e⟩ := hG.directed hr hp
  exact ⟨s,hs,l,.inr fun u le hu => h _ u.property ((A₀).trans le e)
    ⟨_,u.property,(A₀).refl u,rel_pair.mpr ⟨hx,u.property,hu⟩⟩⟩

/-- A failure below the very same projected generic, on the literal
old small signed support. No hypothesis of simultaneous decision. -/
def SettlementFailure (V : ZFSet.{u}) (G : Set (A₀).Conditions) (x : ZFSet.{u}) (K : ZFSet.{u}) :=
  ∃ g ∈ support M n t ∅, ∃ v ∈ G,
    Legal C₀ O₀ M (lifted W P Q₀ n t V) (request M t C₀ K) H₀ t ∅ v.val g ∧ ¬ Uses t ∅ x g ∧
    ∀ u : (A₀).Conditions, (A₀).le u v →
      ¬ Settled M C₀ O₀ (request M t C₀ K) t ∅ x g u.val

end MixedBV.Ground.Relative.Native.Signed
end
