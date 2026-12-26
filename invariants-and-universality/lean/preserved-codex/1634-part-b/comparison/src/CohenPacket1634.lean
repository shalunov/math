import ProductAbstract1634

/-! §16.3.4. Join a single row index, its bound, and countably many
observations into a label for one Cohen real. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround IU1631 IU1632
universe u

abbrev Packet := C K2.{u} × C K2.{u} × (ℕ → C K2.{u})

theorem packetCode (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1) :
    ∃ e : Packet.{u} → C K2.{u}, ∃ d : C K2.{u} → Packet.{u}, ∀ x, d (e x) = x := by
  have hs : #(ℕ → C K2.{u}) = K2 := by
    rw [mk_arrow,lift_uzero,mk_nat,lift_aleph0,mk_ord_toType,(lowPowers hCH).2.1]
  have ht : #(Packet.{u}) = #(C K2.{u}) := by
    unfold Packet
    rw [mk_prod,mk_prod,lift_id,lift_id,lift_id,hs,mk_ord_toType,
      mul_eq_self inf2,mul_eq_self inf2]
  obtain ⟨e⟩ := Cardinal.eq.mp ht
  exact ⟨e,e.symm,e.symm_apply_apply⟩

theorem packetName {P : Type u} [Preorder P] (hc : SparseSpectrum.ClosedBelow K1 P)
    (e : Packet.{u} → C K2.{u}) (d : C K2.{u} → Packet.{u}) (hd : ∀ x, d (e x) = x)
    (i : C K2) (b : Index (PosetRO P) (C K2)) (f : ℕ → Index (PosetRO P) (C K2)) :
    ∃ r : Index (PosetRO P) (C K2), ∀ x, r.piece x ≠ ⊥ →
      (d x).1 = i ∧ r.piece x ≤ b.piece (d x).2.1 ∧
        ∀ n, r.piece x ≤ (f n).piece ((d x).2.2 n) := by
  let X := C K2.{u} × (ℕ → C K2.{u})
  let w (v : X) := b.piece v.1 ⊓ ⨅ n, (f n).piece (v.2 n)
  have ht : (⨆ v, w v) = ⊤ := by
    refine top_unique (b.total.ge.trans (iSup_le fun j => le_of_positive_dense fun p hp => ?_))
    have hω : #(ULift.{u} ℕ) < K1 := by rw [mk_uLift,mk_nat,lift_aleph0]; exact lt_succ _
    obtain ⟨q,hq,g,hg⟩ := ro_decide_short K1 hc hω
      (fun n => (f n.down).piece) p (fun n => le_top.trans (f n.down).total.ge)
    exact ⟨q,hq,(condition_le_iff _ _).mp (le_iSup_of_le (j,fun n => g ⟨n⟩)
      (le_inf ((condition_mono hq).trans ((condition_le_iff _ _).mpr hp))
        (le_iInf fun n => hg ⟨n⟩)))⟩
  have ha ⦃v z : X⦄ (h : v ≠ z) : Disjoint (w v) (w z) := by
    by_cases he : v.1 = z.1
    · obtain ⟨n,hn⟩ := Function.ne_iff.mp (show v.2 ≠ z.2 from fun h' => h (Prod.ext he h'))
      exact ((f n).apart hn).mono (inf_le_right.trans (iInf_le _ n))
        (inf_le_right.trans (iInf_le _ n))
    · exact (b.apart he).mono inf_le_left inf_le_left
  let a : Index (PosetRO P) X := ⟨w,ht,ha⟩
  let c (v : X) := e (i,v)
  refine ⟨pushPart a c,fun x hx => ?_⟩
  have ex : ∃ v, c v = x := by
    by_contra! h
    exact hx (bot_unique (pushBound a c x fun v hv => (h v hv).elim))
  obtain ⟨v,rfl⟩ := ex
  have hle : (pushPart a c).piece (c v) ≤ w v := by
    refine pushBound a c _ fun z hz => ?_
    have he := congrArg d hz
    unfold c at he
    rw [hd,hd] at he
    rw [show z = v from congrArg Prod.snd he]
  unfold c
  rw [hd]
  exact ⟨rfl,hle.trans inf_le_left,fun n => hle.trans (inf_le_right.trans (iInf_le _ n))⟩

end IU1634
end

#print axioms IU1634.packetCode
#print axioms IU1634.packetName
