import LowCard1634
import IU1635Iteration
import ShortPartition1634

/-! The actual order of legal pairs from §16.3.5 at the three cardinals
of §16.3.4. The predicates on the second component are read in the
Boolean algebra of the preparation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order Set EastonGround EastonBV EastonBV.Name IU1631 IU1632
open IU1635 (Gates Data Prep Preparation)
open DeltaCount (Stage)
universe u
local notation "P" => Prep K3 K1
local notation "D" => Data K3 K1
local notation "V" => Stage K2
local notation "B" => PosetRO P
variable {g : Gates K3.{u} K1.{u}}

namespace GateLift

theorem strengthen {p q : P} {d : D} (hq : q ≤ p) (hd : g.Legal p d) : g.Legal q d := by
  intro i a ha
  have he : (q,IU1635.cut i d) ≤ (p,IU1635.cut i d) := ⟨hq,le_rfl⟩
  exact ⟨(g.one i a).lower he (hd i a ha).1,
    fun b hb => (g.two i a b).lower he ((hd i a ha).2 b hb)⟩

def make (p : P) (d : D) (h : g.Legal p d) : g.Full :=
  ⟨(p,d), fun _ _ => mem_univ _, h⟩

theorem below {p q : Prep K3.{u} K1} (h : condition p ≤ condition q) : ∃ r ≤ p, r ≤ q :=
  (lower_mem_double (principalDown P q) p).mp ((condition_le_iff _ _).mp h) p le_rfl

theorem live_of_legal {p : P} {d : D} (h : g.Legal p d) : condition p ≤ g.live d :=
  le_iSup_of_le (⟨p,h⟩ : {r // g.Legal r d}) le_rfl

theorem legal_of_live {p : P} {d : D} (h : condition p ≤ g.live d) :
    ∃ q ≤ p, g.Legal q d := by
  obtain ⟨r,hr,t,ht⟩ := condition_choose h
  obtain ⟨s,hs,hs'⟩ := below ht
  exact ⟨s,hs.trans hr,strengthen hs' t.property⟩

theorem prep_ne (hp : Preparation K2.{u} K3 K1) : Nonempty (Prep K3.{u} K1) :=
  mk_ne_zero_iff.mp (hp.1.trans_ne (aleph0_pos.trans_le inf3).ne')

def constData (d : Data K3.{u} K1) : Index B D := by
  classical
  exact {
    piece := fun e => if e = d then ⊤ else ⊥
    total := top_unique (le_iSup_of_le d (ite_eq_left rfl).ge)
    apart := by
      intro e f h
      by_cases he : e = d
      · rw [ite_eq_right (show f ≠ d from fun hf => h (he.trans hf.symm))]
        exact disjoint_bot_right
      · rw [ite_eq_right he]
        exact disjoint_bot_left
  }

theorem const_eq {d e : Data K3.{u} K1} (h : (constData d).piece e ≠ ⊥) : e = d := by
  classical
  exact Classical.byContradiction fun he => h (ite_eq_right he)

end GateLift
open GateLift

theorem gatesNonempty (hp : Preparation K2.{u} K3 K1) (hs : g.Size) :
    Nonempty g.Full := by
  obtain ⟨p⟩ := prep_ne hp
  obtain ⟨e,he⟩ := hs.2
  let i := zeroColor inf3.{u}
  obtain ⟨r,_,hr⟩ := legal_of_live (p := p) (le_top.trans (he i).ge)
  exact ⟨make r _ hr⟩

theorem gatesSize (hp : Preparation K2.{u} K3 K1) (hs : g.Size) : #g.Full = K3 := by
  refine le_antisymm ((mk_subtype_le _).trans ?_) ?_
  · rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' hp.1.le hs.1).trans_eq (mul_eq_self inf3)
  obtain ⟨p⟩ := prep_ne hp
  obtain ⟨e,he⟩ := hs.2
  choose q _ hq using fun i => legal_of_live (p := p) (le_top.trans (he i).ge)
  let f (i : Stage K3.{u}) : g.Full := make (q i) (e i) (hq i)
  have hi : Function.Injective f :=
    fun _ _ h => e.injective (congrArg (fun v : g.Full => v.val.2) h)
  exact (mk_ord_toType K3).ge.trans (mk_le_of_injective hi)

theorem gatesDense (hp : Preparation K2.{u} K3 K1) (hs : g.Size) :
    ∃ S : Set g.Full, #S ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ S) :=
  ⟨univ,mk_univ.trans_le (gatesSize hp hs).le,fun p => ⟨p,le_rfl,mem_univ _⟩⟩

theorem gatesClosed (hp : Preparation K2.{u} K3 K1) (hc : g.Closed) :
    SparseSpectrum.ClosedBelow K1 g.Full := by
  intro o ho f hf
  have hpcl : SparseSpectrum.ClosedBelow K1 (Prep K3.{u} K1) := hp.2.1
  obtain ⟨p,hp'⟩ := hpcl o ho (fun i => (f i).val.1) (fun _ _ h => (hf h).1)
  let a (i : o.ToType) := constData (f i).val.2
  have h₁ (i : o.ToType) (d : D) : condition p ⊓ (a i).piece d ≤ g.live d := by
    by_cases hd : (a i).piece d = ⊥
    · rw [hd,inf_bot_eq]
      exact bot_le
    rw [const_eq hd]
    exact inf_le_left.trans ((condition_mono (hp' i)).trans (live_of_legal (f i).property.2))
  have h₂ (i j : o.ToType) (hij : i ≤ j) (x y : D)
      (h : condition p ⊓ (a i).piece x ⊓ (a j).piece y ≠ ⊥) : y ≤ x := by
    have hx : (a i).piece x ≠ ⊥ := fun he => h (by rw [he,inf_bot_eq,bot_inf_eq])
    have hy : (a j).piece y ≠ ⊥ := fun he => h (by rw [he,inf_bot_eq])
    rw [const_eq hx,const_eq hy]
    exact (hf hij).2
  obtain ⟨r,hr,w,hw⟩ := condition_choose (hc o ho a (condition p) h₁ h₂)
  obtain ⟨s,hs,hl⟩ := legal_of_live (g := g) (d := w) (hw.trans inf_le_left)
  refine ⟨make s w hl,fun i => ⟨hs.trans (hr.trans (hp' i)), ?_⟩⟩
  obtain ⟨t,_,d,hd⟩ := condition_choose ((hw.trans inf_le_right).trans (iInf_le _ i))
  have hn : (a i).piece d.val ≠ ⊥ :=
    fun he => roSet_bot t ((condition_le_iff _ _).mp (hd.trans_eq he))
  exact (show w ≤ (f i).val.2 from d.property.trans_eq (const_eq hn))

/-- In the preparation universe, a cofinal image in ℵ₂ of ≤ ℵ₁
indices would give a covering matrix indexed by their product with
ℵ₁. Use the preparation's own preservation assertion. -/
theorem prepMiddle (hp : Preparation K2.{u} K3 K1) :
    Protects (Prep K3.{u} K1) V K1 := by
  intro J hJ F _ hu
  have hh : (cardinalCollapseTruth K2 : PosetRO (Prep K3.{u} K1)) = ⊥ :=
    hp.2.2.2.1.1 K2 inf2
  let e (b : Stage K2.{u}) := Classical.choice (toSmall (smallSlice inf1 b))
  let code (r : Stage K1.{u}) (x b : Stage K2.{u}) := ∃ h : x ≤ b, e b ⟨x,h⟩ = r
  let G (j : J × Stage K1.{u}) (x : V) := ⨆ b : {b // code j.2 x b}, F j.1 b.val
  have hsize : #(J × Stage K1.{u}) < K2 := by
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact ((mul_le_mul' hJ le_rfl).trans_eq (mul_eq_self inf1)).trans_lt (lt_succ _)
  have huniq (j : J × Stage K1.{u}) (x y : V) (hne : x ≠ y) :
      Disjoint (G j x) (G j y) := by
    refine iSup_disjoint_iff.mpr fun b => disjoint_iSup_iff.mpr fun c =>
      hu j.1 _ _ ?_
    intro he
    obtain ⟨hx,ex⟩ := b.property
    obtain ⟨hy,ey⟩ := (show code j.2 y b.val from he.symm ▸ c.property)
    exact hne (congrArg Subtype.val ((e b.val).injective (ex.trans ey.symm)))
  refine bot_unique (le_trans ?_ (noShortMatrix hh hsize G huniq).le)
  refine le_iInf fun x => (iInf_le _ x).trans (iSup_le fun j => iSup_le fun b => ?_)
  exact le_iSup_of_le (j,e b.val ⟨x,(show x < b.val from b.property).le⟩)
    (le_iSup_of_le ⟨b.val,(show x < b.val from b.property).le,rfl⟩ le_rfl)

end IU1634
end

#print axioms IU1634.gatesClosed
#print axioms IU1634.prepMiddle
