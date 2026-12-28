import IU13BNativePayoffTwo
import IU13BNativeBinaryWadgeTransport
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.InternalTree.Rise

namespace IU13B1.Skipped
variable {V : ZFCModel.{0}}

theorem native_micro_extract {d f : V.obj} (m : V.Map d V.omega V.omega)
    (fm : V.Map f (V.power V.omega) (V.power V.omega))
    (read : ∀ y, real V y → ∀ i, V.mem i V.omega →
      (V.mem i (V.app f y) ↔ V.mem (V.app d i) y)) :
    ∃ F, Extract V F ∧ ∀ y, real V y → F y = V.app f y := by
  have cut (y : V.obj) : ∃ s, ∀ i, V.mem i s ↔ V.mem i V.omega ∧
      ∃ j, V.atPair d i j ∧ V.mem j y :=
    V.cut V.omega (push d (V.env y))
      (fun a => ∃ j, V.atPair (a 1) (a 0) j ∧ V.mem j (a 2)) (by sets16410)
  choose F h using cut
  have fr y : real V (F y) := (V.laws.power_spec _ _).mpr (fun _ t => ((h y _).mp t).1)
  refine ⟨F,⟨fr,?_⟩,?_⟩
  · intro Y reg
    refine ⟨fun _ => fr _,?_⟩
    intro Γ ρ i li
    have q : ScanTest V ρ (fun s r => ∃ j, V.mem j V.omega ∧ V.atPair d (i s) j ∧ V.mem j (Y r)) :=
      ScanTest.some ((native_scan_fixed_pair d li.prev (Label.top _)).both (reg.2 (Label.top _)))
    exact q.iff_of fun s r => ⟨fun ⟨j,_,e,v⟩ => (h _ _).mpr ⟨(pair_domain m e).1,j,e,v⟩,
      fun z => by
        obtain ⟨_,j,e,v⟩ := (h _ _).mp z
        exact ⟨j,(pair_domain m e).2,e,v⟩⟩
  · intro y hy
    apply Wadge.real_ext (fr _) (fm.2 _ hy).1
    intro i iw
    have q : (∃ j, V.atPair d i j ∧ V.mem j y) ↔ V.mem (V.app d i) y :=
      ⟨fun ⟨j,dj,jy⟩ => (map_at m dj).symm ▸ jy,fun t => ⟨_,(m.2 _ iw).2,t⟩⟩
    exact (h _ _).trans ((and_iff_right iw).trans (q.trans (read y hy i iw).symm))

theorem native_micro_legal_scan {Γ : Type} {ρ : Γ → Nat → V.obj} (d : V.obj)
    {X : V.obj → V.obj} (rx : Register V X) :
    ScanTest V ρ (fun _ r => LeadMicroLegal V d (X r)) := by
  have q : ScanTest V ρ (fun _ r => ∀ k, V.mem k V.omega → V.mem k (X r) →
      ∃ i, V.mem i V.omega ∧ V.atPair d i k) := by
    apply ScanTest.all
    apply ScanTest.imp (rx.2 (Label.top _))
    apply ScanTest.some
    exact native_scan_fixed_pair d (Label.top _) (Label.top _).prev
  exact q.iff_of fun _ r => ⟨fun h i ix => h i ((V.laws.power_spec _ _).mp (rx.1 r) _ ix) ix,
    fun h i _ => h i⟩

private theorem micro_legal_inter {d : V.obj} {P : V.obj → V.obj → Prop}
    (h : Two V P) : Two V (fun l r => LeadMicroLegal V d l ∧ P l r) := by
  obtain ⟨T,t,b⟩ := h
  refine ⟨fun l r q w => LeadMicroLegal V d l ∧ T l r q w,?_ ,?_⟩
  · intro X Y Z W rx ry rz rw
    exact ((native_micro_legal_scan (ρ := fun (_ : Unit) _ => V.empty) d rx).1 ()).both (t X Y Z W rx ry rz rw)
  · intro l r hl hr
    refine (and_congr_right (fun _ => b _ _ hl hr)).trans ?_
    constructor
    · rintro ⟨lg,z,zr,h⟩
      exact ⟨z,zr,fun w wr => ⟨lg,h _ wr⟩⟩
    · rintro ⟨z,zr,h⟩
      have empty : real V V.empty := (V.laws.power_spec _ _).mpr (fun y p => (V.laws.empty_spec y p).elim)
      exact ⟨(h _ empty).1,z,zr,fun w wr => (h _ wr).2⟩

private theorem micro_illegal_union {d : V.obj} {P : V.obj → V.obj → Prop}
    (h : Two V P) : Two V (fun l r => ¬LeadMicroLegal V d l ∨ P l r) := by
  classical
  obtain ⟨T,t,b⟩ := h
  refine ⟨fun l r q w => ¬LeadMicroLegal V d l ∨ T l r q w,?_ ,?_⟩
  · intro X Y Z W rx ry rz rw
    have a := ((native_micro_legal_scan (ρ := fun (_ : Unit) _ => V.empty) d rx).1 ()).neg
    exact (a.neg.both (t X Y Z W rx ry rz rw).neg).neg.agree (by
      intro s _
      constructor
      · intro h
        by_cases q : LeadMicroLegal V d (X s)
        · exact .inr (Classical.byContradiction fun n => h ⟨not_not.mpr q,n⟩)
        · exact .inl q
      · rintro (q|q) ⟨nn,h⟩
        · exact nn q
        · exact h q)
  · intro l r hl hr
    have empty : real V V.empty := (V.laws.power_spec _ _).mpr (fun y p => (V.laws.empty_spec y p).elim)
    refine (or_congr Iff.rfl (b _ _ hl hr)).trans ?_
    constructor
    · rintro (n|⟨z,zr,h⟩)
      · exact ⟨V.empty,empty,fun _ _ => .inl n⟩
      · exact ⟨z,zr,fun w wr => .inr (h _ wr)⟩
    · rintro ⟨z,zr,h⟩
      by_cases q : LeadMicroLegal V d l
      · exact .inr ⟨z,zr,fun w wr => (h _ wr).resolve_left (fun a => a q)⟩
      · exact .inl q

theorem native_binary_payoff_both_classes
    {π F k d a b P D pad pack f g h W A R S B K Q : V.obj}
    (grid : Grid V π) (num : Numbering V k) {word : V.obj} (dm : V.Map word F V.omega)
    (di : ∀ s t c, V.mem s F → V.mem t F → V.atPair word s c → V.atPair word t c → s = t)
    (rR : real V R) (rS : real V S) (out : Outcomes V F word k R S Q)
    (codec : MicroRealCodec V d a b P D pad pack f g h)
    (arena : V.Rel (V.power V.omega) (V.power V.omega) B (BinaryWadgeLead V d f g h W A))
    (pair : V.Product (V.power V.omega) (V.power V.omega) K)
    (payoff : coded_payoff V K W A Q) :
    Two V (V.atPair B) ∧ Two V (fun l r => ¬V.atPair B l r) := by
  obtain ⟨F₀,f₀,fr⟩ := native_micro_extract (codec.layout.slot_map .first) codec.out₀_map
    (fun _ hy _ hi => codec.outRead .first hy hi)
  obtain ⟨F₁,f₁,gr⟩ := native_micro_extract (codec.layout.slot_map .second) codec.out₁_map
    (fun _ hy _ hi => codec.outRead .second hy hi)
  obtain ⟨F₂,f₂,rr⟩ := native_micro_extract (codec.layout.slot_map .third) codec.out₂_map
    (fun _ hy _ hi => codec.outRead .third hy hi)
  obtain ⟨a₀,b₀⟩ := native_original_payoff_two grid num dm di rR rS out f₀ f₀ f₁ f₂
  obtain ⟨G,ge,gq⟩ := micro_legal_inter (d := d) b₀
  obtain ⟨H,he,hq⟩ := micro_illegal_union (d := d) a₀
  have exact' {l r : V.obj} (hl : real V l) (hr : real V r) : V.atPair B l r ↔
      LeadMicroLegal V d l ∧ ¬V.atPair Q (V.ordered (F₀ l) (F₀ r)) (V.ordered (F₁ r) (F₂ r)) := by
    rw [fr _ hl,fr _ hr,gr _ hr,rr _ hr]
    refine (native_binary_coded_read codec arena pair payoff hl hr).trans ?_
    have q := (out _ _ _ _ (codec.out₀_map.2 _ hl).1 (codec.out₀_map.2 _ hr).1
      (codec.out₁_map.2 _ hr).1 (codec.out₂_map.2 _ hr).1).1
    exact and_congr_right (fun _ => not_congr ⟨fun z => z.2.2,fun z =>
      let p := q.mp z
      ⟨p.1,p.2.1,z⟩⟩)
  refine ⟨⟨G,ge,fun l r hl hr => (exact' hl hr).trans (gq _ _ hl hr)⟩,
    ⟨H,he,?_⟩⟩
  intro l r hl hr
  have n : (¬(LeadMicroLegal V d l ∧ ¬V.atPair Q (V.ordered (F₀ l) (F₀ r)) (V.ordered (F₁ r) (F₂ r)))) ↔
      (¬LeadMicroLegal V d l ∨ V.atPair Q (V.ordered (F₀ l) (F₀ r)) (V.ordered (F₁ r) (F₂ r))) := by
    classical
    rw [not_and_or,not_not]
  exact (not_congr (exact' hl hr)).trans (n.trans (hq _ _ hl hr))

end IU13B1.Skipped
