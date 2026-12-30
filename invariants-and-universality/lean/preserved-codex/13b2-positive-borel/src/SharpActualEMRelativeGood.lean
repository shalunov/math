import SharpActualEMGoodTails
import SharpActualEMRelativeClass
import SharpActualEMNamedGood
import SharpActualEMMarkedName
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A B α β γ x X R f T u : V.obj} {J : V.obj → Prop}

/-- Only ordinary goodness is transferred to the new mark by
relativization. The marked cuts are recovered using actual slices. -/
theorem sharp_actual_em_relative_ground (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β)
    (good : goodAt V (sharpLiteralConstructible V A) J (fun z => z = A)) :
    groundGood V A J := by
  have ord := fun i h => (tail.ord i h).1
  refine ⟨ord,tail.blocks,good,?_,fun _ hi => sharp_actual_em_inner_limits tail hi⟩
  intro i hi _ _
  obtain ⟨K,_,_,_,_,f⟩ := sharp_actual_em_cut_at A (ord _ hi)
  have lk := sharp_actual_em_order_last f.1.2
  refine ⟨K,lk,sharp_actual_em_receiver_elementary ord
    (sharp_actual_em_receiver_cofinal og tail.blocks) ?_ hi lk⟩
  intro k j U W hk hj kj lu lw
  obtain ⟨_,_,_,_,r,full⟩ := sharp_actual_em_cut_frame (ord _ hk) lu
  obtain ⟨_,_,_,_,s,_⟩ := sharp_actual_em_cut_frame (ord _ hj) lw
  obtain ⟨φ,read⟩ := sharp_actual_em_tail_pair_formula og ag tail
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  have lim := sharp_actual_em_inner_limits tail hk
  have ok := (sharp_actual_em_pair_bridge G ord tail.blocks r s kj lim).mpr
  have closed := ok (by
    intro b p q bk jp jq later' pq yes
    have bp := (ord _ jp).1 _ later' _ ((ord _ hj).1 _ kj _ bk)
    exact (read _ _ _ (ord _ hj) kj bk).mp
      ((sharp_actual_em_pair_inner ord good bk hk hj jp jq kj later' pq φ).mpr
        ((read _ _ _ (ord _ jq) pq bp).mpr yes)))
  have eq := (sharp_actual_em_negative_closed_iff G r s kj).mp closed
  exact (sharp_actual_em_pairwise_elementary (sharp_actual_em_cut_sub r s kj) r.2 s.2
    (fun c a cc am => eq _ _ cc ((full _).mpr am))).2

theorem sharp_actual_em_named_tail (ob : V.Ordinal β) (bb : V.sub B β)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β)
    (name : ∃ φ : Formula, ∀ y, sharpLiteralConstructible V B y →
      (sharpClassSat V.mem (sharpLiteralConstructible V B)
        (push y (push α (push β (V.env B)))) φ ↔ y = A))
    (ac : sharpLiteralConstructible V B A)
    (og : V.Ordinal γ) (ag : V.sub A γ) (small : α = γ ∨ V.mem α γ) :
    forcingTail V (sharpLiteralConstructible V A) (fun i => J i ∧ V.mem γ i)
      (fun z => z = A) γ := by
  obtain ⟨ψ,sub⟩ := sharp_actual_em_relative_definition ob bb tail ac
  have raised := sharp_actual_em_raise_tail tail og
  have old : forcingTail V (sharpLiteralConstructible V B) (fun i => J i ∧ V.mem γ i)
      (fun z => z = B) β :=
    ⟨fun i h => tail.ord i h.1,raised.blocks,raised.good,raised.cuts⟩
  have lo (i : V.obj) (h : J i ∧ V.mem γ i) : V.mem α i :=
    small.elim (fun e => e.symm ▸ h.2) ((tail.ord _ h.1).1.1 _ h.2 _)
  have good := sharp_actual_em_named_good old name ac lo ψ sub
  have gr := sharp_actual_em_relative_ground og ag old good
  exact sharp_actual_em_ground_forcing og ag gr (fun _ h => h.2)

/-- For a bounded input the resulting tail lives on the actual L[x].
All three inputs are the original receiver inputs. -/
theorem sharp_actual_em_bounded_tail (m : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β)
    (bx : sharpEMBoundedMark V x) :
    ∃ γ, V.Ordinal γ ∧ V.sub β γ ∧ V.sub x γ ∧
      forcingTail V (sharpLiteralConstructible V x) (fun i => J i ∧ V.mem γ i)
        (fun z => z = x) γ := by
  obtain ⟨b,ob,_,bb,xb,_⟩ := sharp_actual_em_marked_bound m.addresses.ord m.bounded hx
  have oa := m.addresses.square.1
  have large : ∃ γ, V.Ordinal γ ∧ V.sub b γ ∧ (α = γ ∨ V.mem α γ) := by
    rcases sharp_actual_em_receiver_compare oa ob with eq|ab|ba
    · exact ⟨b,ob,fun _ h => h,.inl eq⟩
    · exact ⟨b,ob,fun _ h => h,.inr ab⟩
    · exact ⟨α,oa,oa.1 _ ba,.inl rfl⟩
  obtain ⟨γ,og,bg,small⟩ := large
  have xg : V.sub x γ := fun z zx => bg _ (xb bx z zx)
  exact ⟨γ,og,fun z zb => bg _ (bb z zb),xg,
    sharp_actual_em_named_tail m.addresses.ord m.bounded tail
      (sharp_actual_em_marked_name m) hx og xg small⟩
end IU13B2.Dyadic.InternalTree.Loom
