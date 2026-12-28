import IU11121RowsClipRank
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Tap (V : ZFCModel.{0}) (o v U u M X Y n : V.obj) :=
  ∃ a, V.atPair u n a ∧
    ((¬ V.mem n M ∧ V.atPair U a v) ∨ (V.mem n M ∧
       ∃ t, (a = V.ordered o t ∧ V.atPair X t v) ∨ (a = V.ordered v t ∧ V.atPair Y t v)))

theorem tap_direct (mu : V.Map u V.omega j) (mn : V.mem n V.omega) (off : ¬ V.mem n E) :
    Tap V V.empty V.one U u E X Y n ↔ V.atPair U (V.app u n) V.one := by
  refine ⟨?_,fun h => ⟨_,(mu.2 n mn).2,.inl ⟨off,h⟩⟩⟩
  rintro ⟨a,ma,h⟩
  exact (map_at mu ma).symm ▸ (h.resolve_right fun b => off b.1).2

theorem tap_axis (mu : V.Map u V.omega j) (mn : V.mem n V.omega) (on' : V.mem n E)
    (axis : V.app u n = V.ordered v t) :
    Tap V V.empty V.one U u E X Y n ↔
      ((v = V.empty ∧ V.atPair X t V.one) ∨ (v = V.one ∧ V.atPair Y t V.one)) := by
  constructor
  · rintro ⟨a,ma,h⟩
    obtain ⟨_,s,b⟩ := h.resolve_left fun h => h.1 on'
    have eq := axis.symm.trans (map_at mu ma)
    rcases b with ⟨e,p⟩|⟨e,p⟩
    · obtain ⟨l,rfl⟩ := ordered_inj (M := V) (eq.trans e)
      exact .inl ⟨l,p⟩
    obtain ⟨l,rfl⟩ := ordered_inj (M := V) (eq.trans e)
    exact .inr ⟨l,p⟩
  intro h
  refine ⟨_,(mu.2 _ mn).2,.inr ⟨on',t,?_⟩⟩
  rw [axis]
  exact h.imp (fun ⟨e,m⟩ => ⟨e ▸ rfl,m⟩) (fun ⟨e,m⟩ => ⟨e ▸ rfl,m⟩)

def UpperTest (V : ZFCModel.{0}) (v Q x l n t : V.obj) :=
  ∃ q, V.mem q Q ∧ ∃ r, V.mem r Q ∧ V.mem q t ∧ ¬ V.mem r t ∧
    ∀ z u, V.mem z x → V.atPair l z u → V.mem q u → ¬ V.mem r u → V.atPair z n v

def BoardOne (V : ZFCModel.{0}) (o v ω i x Q l U u E n a : V.obj) :=
  ∀ r s, V.mem r i → V.mem s i →
    ∀ w, V.atPair u n w →
      (¬ V.mem n E → (V.atPair a r s ↔ V.atPair U w v)) ∧
      (V.mem n E → ∀ t, V.mem t ω →
        (w = V.ordered o t → (V.atPair a r s ↔ UpperTest V v Q x l t r)) ∧
        (w = V.ordered v t → (V.atPair a r s ↔ UpperTest V v Q x l t s)))

theorem switch_panel (bi : BorelI V.toSets i B) (prod : Product V.toSets i B i B p d)
    (en : IU11122.Enumerated V Q) (mu : V.Map u V.omega j)
    (ok : ∀ n, V.mem n V.omega → V.mem n E → ∃ v t,
      V.mem v V.two ∧ V.mem t V.omega ∧ V.app u n = V.ordered v t) (x l U : V.obj)
    (mn : V.mem n V.omega) :
    ∃ a, V.mem a d ∧ BoardOne V V.empty V.one V.omega i x Q l U u E n a := by
  by_cases on' : V.mem n E
  · obtain ⟨v,t,mv,mt,eq⟩ := ok n mn on'
    obtain ⟨e,me,ev⟩ := obs_high bi en x l t
    rcases (two_iff V.laws _).mp mv with rfl|rfl
    · obtain ⟨a,pr⟩ := V.cartesian e i
      refine ⟨a,prod.2.2.1 _ ⟨_,_,me,bi.2.1.2.1,pr⟩,?_⟩
      intro r s mr ms w aw
      refine ⟨fun h => (h on').elim,fun _ q _ => ?_⟩
      have h := eq.symm.trans (map_at mu aw)
      constructor
      · intro z
        obtain rfl := (ordered_inj (M := V) (h.trans z)).2
        exact ((prod_mem (V := V) pr).trans (and_iff_left ms)).trans (ev r mr)
      exact fun z => ((one_ne V.laws).symm (ordered_inj (M := V) (h.trans z)).1).elim
    obtain ⟨a,pr⟩ := V.cartesian i e
    refine ⟨a,prod.2.2.1 _ ⟨_,_,bi.2.1.2.1,me,pr⟩,?_⟩
    intro r s mr ms w aw
    refine ⟨fun h => (h on').elim,fun _ q _ => ?_⟩
    have h := eq.symm.trans (map_at mu aw)
    refine ⟨fun z => (one_ne V.laws (ordered_inj (M := V) (h.trans z)).1).elim,?_⟩
    intro z
    obtain rfl := (ordered_inj (M := V) (h.trans z)).2
    exact ((prod_mem (V := V) pr).trans (and_iff_right mr)).trans (ev s ms)
  by_cases h : V.atPair U (V.app u n) V.one
  · refine ⟨p,prod.2.1.2.1,?_⟩
    intro r s mr ms w aw
    exact ⟨fun _ => iff_of_true ((prod_mem prod.1).mpr ⟨mr,ms⟩) (map_at mu aw ▸ h),
      fun m => (on' m).elim⟩
  refine ⟨V.empty,sigma_empty prod.2.1,?_⟩
  intro r s _ _ w aw
  exact ⟨fun _ => iff_of_false (V.laws.empty_spec _) (fun p => h ((map_at mu aw).symm ▸ p)),
    fun m => (on' m).elim⟩

end
end IU11121.Spectra.FreshRows
