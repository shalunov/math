import IU13BNativePayoffHit
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

namespace IU13B1.Skipped
variable {V : ZFCModel.{0}} {Γ : Type} {ρ : Γ → Nat → V.obj}

theorem native_scan_fixed_packet_entry (K flag : V.obj) {c i j : Γ → V.obj}
    (lc : Label (V := V) ρ c) (li : Label (V := V) ρ i) (lj : Label (V := V) ρ j) :
    ScanTest V ρ (fun z _ => V.atPair K (c z) (V.ordered flag (V.ordered (i z) (j z)))) := by
  have d : V.D (fun s => ∃ p q, p = V.ordered (s 2) (s 3) ∧ q = V.ordered (s 4) p ∧
    V.atPair (s 5) (s 1) q) := by sets16410
  obtain ⟨φ,e⟩ := d
  refine ⟨fun _ => constant_event _ _,push c (push i (push j (push (fun _ => flag) (fun _ _ => K)))),φ,?_,fun z r => ?_⟩
  · rintro (_|(_|(_|(_|n))))
    · exact lc
    · exact li
    · exact lj
    · exact Label.fixed _
    exact Label.fixed _
  exact (e _).trans ⟨by rintro ⟨_,_,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem native_scan_fixed_packet_bit (K flag : V.obj) {c i : Γ → V.obj}
    (lc : Label (V := V) ρ c) (li : Label (V := V) ρ i) :
    ScanTest V ρ (fun z _ => V.atPair K (c z) (V.ordered flag (i z))) := by
  have d : V.D (fun s => ∃ p, p = V.ordered (s 3) (s 2) ∧ V.atPair (s 4) (s 1) p) := by sets16410
  obtain ⟨φ,e⟩ := d
  refine ⟨fun _ => constant_event _ _,push c (push i (push (fun _ => flag) (fun _ _ => K))),φ,?_,fun z r => ?_⟩
  · rintro (_|(_|(_|n)))
    · exact lc
    · exact li
    · exact Label.fixed _
    exact Label.fixed _
  exact (e _).trans ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩

theorem native_numeric_hit_scan (π L B E : V.obj) {R x y a b : V.obj → V.obj}
    (rR : Register V R) (rx : Register V x) (ry : Register V y)
    (ra : Register V a) (rb : Register V b) :
    ScanTest V ρ (fun _ r => NativeNumericHit V π L B E (R r) (x r) (y r) (a r) (b r)) := by
  unfold NativeNumericHit
  apply ScanTest.some
  apply ScanTest.both (rR.2 (Label.top _))
  apply ScanTest.some
  apply ScanTest.both (native_scan_fixed_pair L (Label.top _).prev (Label.top _))
  apply ScanTest.both
  · apply ScanTest.all
    apply ScanTest.imp (ScanTest.atom (Label.top _) (Label.top _).prev)
    exact ((rx.2 (Label.top _)).equiv (native_scan_fixed_packet_bit B V.empty (Label.top _).prev.prev (Label.top _))).both
      ((ry.2 (Label.top _)).equiv (native_scan_fixed_packet_bit B V.one (Label.top _).prev.prev (Label.top _)))
  apply ScanTest.all
  apply ScanTest.all
  exact ((native_scan_fixed_packet_entry E V.empty (Label.top _).prev.prev.prev (Label.top _).prev (Label.top _)).imp
    (ra.bit π (Label.top _).prev (Label.top _))).both
    ((native_scan_fixed_packet_entry E V.one (Label.top _).prev.prev.prev (Label.top _).prev (Label.top _)).imp
    (rb.bit π (Label.top _).prev (Label.top _)))

end IU13B1.Skipped
