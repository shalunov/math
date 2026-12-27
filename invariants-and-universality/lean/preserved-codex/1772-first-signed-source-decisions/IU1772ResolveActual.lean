import IU1772ResolveDecisions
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


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

variable (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) U)
local notation "Q₀" => firstOrder d₀.space hn ht hy
local notation "A₀" => together d₀.space P₀ Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "F₀" => request M t C₀ K
include lbl

theorem prefix_closed (H : Hyp M D L) : Indexed M C₀ ∧ ClosedAt A₀ n := by
  have W := d₀.space
  have cn := indexed_part W (base_index W H) d₀.ordinal lbl.1
  have ct := indexed_part W (base_index W H) d₀.ordinal lbl.2.1
  have reg := (d₀.true_labels hi lbl).2.1
  exact ⟨Indexed.product W H (site_index d₀ hi H) (first_indices W H hn ct hy),
    closed_pair W P₀ Q₀ hn (site_closed d₀ hi lbl H) (closed_first W H cn reg ct hy)⟩

theorem prefix_decide (h : Hyp M D L) (hk : K ∈ M) (hx : x ∈ t)
    (sg : g ∈ support M n t ∅) (p : (A₀).Conditions) :
    ∃ q, (A₀).le q p ∧ Decides C₀ O₀ F₀ t ∅ x q.val g := by
  have W := d₀.space
  have reg := (d₀.true_labels hi lbl).2.1
  obtain ⟨idc,closed⟩ := prefix_closed d₀ hi lbl hn ht hy h
  have hf := guest_mem W ht (A₀).carrier_mem (zero_mem W ht (A₀).carrier_mem hk)
  exact decide_support W hn reg.1.1 idc closed hf ht (empty_mem W ht) hx sg p

theorem prefix_settle (h : Hyp M D L) (hk : K ∈ M) (hx : x ∈ t)
    (sg : g ∈ support M n t ∅) (p : (A₀).Conditions)
    (legal : Legal C₀ O₀ M R F₀ H t ∅ p.val g) :
    ∃ u : (A₀).Conditions, (A₀).le u p ∧ Settled M C₀ O₀ F₀ t ∅ x g u.val := by
  obtain ⟨q,l,bits⟩ := prefix_decide d₀ hi lbl hn ht hy h hk hx sg p
  obtain ⟨u,k,s⟩ := settle_decided d₀.space P₀ hn ht hy (d₀.true_labels hi lbl).2.1
    sg q (Legal.lower l legal) bits
  exact ⟨u,(A₀).trans k l,s⟩

theorem no_sign_failure (h : Hyp M D L) (hk : K ∈ M) (hx : x ∈ t)
    (H : ZFSet.{u}) (G : Set (A₀).Conditions) :
    ¬ SignFailure d₀.space P₀ hn ht hy H G x K := by
  rintro ⟨g,sg,_,v,_,_,_,fail⟩
  obtain ⟨q,l,bits⟩ := prefix_decide d₀ hi lbl hn ht hy h hk hx sg v
  obtain ⟨y,yt,w,wt,k,no⟩ := fail q l
  exact no (bits y yt w wt k)

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
