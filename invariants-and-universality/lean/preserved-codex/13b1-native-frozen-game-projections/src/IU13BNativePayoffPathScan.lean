import IU13BNativePayoffNumericPath
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

namespace IU13B1.Skipped
variable {V : ZFCModel.{0}} {Γ : Type} {ρ : Γ → Nat → V.obj}

theorem native_scan_fixed_pair (K : V.obj) {x y : Γ → V.obj}
    (lx : Label (V := V) ρ x) (ly : Label (V := V) ρ y) :
    ScanTest V ρ (fun z _ => V.atPair K (x z) (y z)) := by
  have d : V.D (fun s => V.atPair (s 3) (s 1) (s 2)) := by sets16410
  obtain ⟨φ,e⟩ := d
  refine ⟨fun _ => constant_event _ _,push x (push y (fun _ _ => K)),φ,?_,fun z r => e _⟩
  rintro (_|(_|_))
  · exact lx
  · exact ly
  exact Label.fixed _

theorem native_scan_fixed_entry (K : V.obj) {c i z : Γ → V.obj}
    (lc : Label (V := V) ρ c) (li : Label (V := V) ρ i) (lz : Label (V := V) ρ z) :
    ScanTest V ρ (fun u _ => V.atPair K (c u) (V.ordered (i u) (z u))) := by
  have d : V.D (fun s => ∃ p, p = V.ordered (s 2) (s 3) ∧
    V.atPair (s 4) (s 1) p) := by sets16410
  obtain ⟨φ,e⟩ := d
  refine ⟨fun _ => constant_event _ _,push c (push i (push z (fun _ _ => K))),φ,?_,fun u r => ?_⟩
  · rintro (_|(_|(_|_)))
    · exact lc
    · exact li
    · exact lz
    exact Label.fixed _
  exact (e _).trans ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩

def NativeBitMalformed (V : ZFCModel.{0}) (π B x b : V.obj) :=
  ∃ c, V.mem c V.omega ∧ ∃ t, V.mem t V.omega ∧
    Bit V π b V.empty c ∧ Bit V π b V.one t ∧ V.atPair B c t ∧ V.mem t x ∧ ¬V.mem c x

def NativeBitLevel (V : ZFCModel.{0}) (π L R x b n : V.obj) :=
  ∃ c, V.mem c V.omega ∧ V.atPair L c n ∧ V.mem c x ∧
    ∀ i, V.mem i V.omega → ∀ z, V.mem z V.omega →
      V.atPair R c (V.ordered i z) → Bit V π b i z

theorem native_bit_path_scan (π L R B : V.obj) {x b : V.obj → V.obj}
    (rx : Register V x) (rb : Register V b) :
    ScanTest V ρ (fun _ r => NativeBitMalformed V π B (x r) (b r) ∨
      ∀ n, V.mem n V.omega → NativeBitLevel V π L R (x r) (b r) n) := by
  apply ScanTest.either
  · unfold NativeBitMalformed
    apply ScanTest.some
    apply ScanTest.some
    exact (rb.bit π (Label.fixed _) (Label.top _).prev).both
      ((rb.bit π (Label.fixed _) (Label.top _)).both
        ((native_scan_fixed_pair B (Label.top _).prev (Label.top _)).both
          ((rx.2 (Label.top _)).both ((rx.2 (Label.top _).prev).neg))))
  apply ScanTest.all
  unfold NativeBitLevel
  apply ScanTest.some
  apply ScanTest.both (native_scan_fixed_pair L (Label.top _) (Label.top _).prev)
  apply ScanTest.both (rx.2 (Label.top _))
  apply ScanTest.all
  apply ScanTest.all
  exact (native_scan_fixed_entry R (Label.top _).prev.prev (Label.top _).prev (Label.top _)).imp
    (rb.bit π (Label.top _).prev (Label.top _))

theorem native_bit_path_exact {π P L R B F d x b code : V.obj}
    (dm : V.Map d F V.omega) (bm : V.Map b V.omega V.omega)
    (di : ∀ s t c, V.mem s F → V.mem t F → V.atPair d s c → V.atPair d t c → s = t)
    (p : V.Product V.omega V.omega P)
    (l : V.Rel V.omega V.omega L (fun c n => ∃ s, V.mem s F ∧ V.atPair d s c ∧ V.Map s n V.omega))
    (r : V.Rel V.omega P R (fun c p => ∃ s i z, V.mem s F ∧ V.atPair d s c ∧ p = V.ordered i z ∧ V.atPair s i z))
    (bb : V.Rel V.omega V.omega B (fun c b => ∃ s t, V.mem s F ∧ V.mem t F ∧
       V.atPair d s c ∧ V.atPair d t b ∧ V.sub s t))
    (fb : ∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π code i j ↔ V.atPair b i j)) :
    (NativeBitMalformed V π B x code ∨ ∀ n, V.mem n V.omega → NativeBitLevel V π L R x code n) ↔
      pathCheck V F d x b := by
  rw [native_path_decomposition]
  apply or_congr
  · rw [native_numeric_malformed dm bm bb]
    have w₀ : V.mem V.empty V.omega := V.laws.infinity.1.1
    have w₁ : V.mem V.one V.omega := V.laws.infinity.1.2 _ w₀
    constructor
    · rintro ⟨c,cw,t,tw,c₀,t₁,h,y,z⟩
      have e := map_at bm ((fb _ _ w₀ cw).mp c₀)
      have f := map_at bm ((fb _ _ w₁ tw).mp t₁)
      rw [e,f]
      exact ⟨h,y,z⟩
    · rintro ⟨h,y,z⟩
      exact ⟨_,(bm.2 _ w₀).1,_,(bm.2 _ w₁).1,(fb _ _ w₀ (bm.2 _ w₀).1).mpr (bm.2 _ w₀).2,
        (fb _ _ w₁ (bm.2 _ w₁).1).mpr (bm.2 _ w₁).2,h,y,z⟩
  apply forall_congr'; intro n
  apply imp_congr_right; intro hn
  refine Iff.trans ?_ (native_numeric_level hn dm di p l r)
  unfold NativeBitLevel NativeNumericLevel
  apply exists_congr; intro c
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · intro h i j iw jw g
    exact (fb _ _ iw jw).mp (h _ iw _ jw g)
  · intro h i iw j jw g
    exact (fb _ _ iw jw).mpr (h _ _ iw jw g)

end IU13B1.Skipped
