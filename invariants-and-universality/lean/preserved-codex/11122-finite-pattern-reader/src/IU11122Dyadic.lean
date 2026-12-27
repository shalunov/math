import IU11122SmallEvents
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

theorem bounded_last (V : ZFCModel.{0}) (s : V.obj) {n : V.obj}
    (hn : V.mem n V.omega) (ne : ∃ i, V.mem i n ∧ V.mem i s) :
    ∃ i, V.mem i n ∧ V.mem i s ∧
      ∀ k, V.mem k n → V.mem k s → ¬ V.mem i k := by
  have ind := V.induct (V.env s) (fun z =>
    (∃ i, V.mem i (z 0) ∧ V.mem i (z 1)) →
    ∃ i, V.mem i (z 0) ∧ V.mem i (z 1) ∧
      ∀ k, V.mem k (z 0) → V.mem k (z 1) → ¬ V.mem i k) (by int16410)
  refine ind ?_ ?_ n hn ne
  · rintro ⟨i,h,_⟩
    exact (V.laws.empty_spec i h).elim
  intro m hm ih h
  by_cases ms : V.mem m s
  · refine ⟨m,(V.mem_succ _ _).mpr (.inr rfl),ms,?_⟩
    intro k hk _ l
    rcases (V.mem_succ _ _).mp hk with e|e
    · exact not_self V m ((num_card V hm).1.1 _ e _ l)
    · exact not_self V m (e ▸ l)
  obtain ⟨a,ha,ma⟩ := h
  obtain ⟨i,hi,mi,great⟩ := ih ⟨a,((V.mem_succ _ _).mp ha).resolve_right
    (fun e => ms (e ▸ ma)),ma⟩
  exact ⟨i,(V.mem_succ _ _).mpr (.inl hi),mi,fun k hk mk =>
    great k (((V.mem_succ _ _).mp hk).resolve_right (fun e => ms (e ▸ mk))) mk⟩

structure Dyadic (V : ZFCModel.{0}) (f : V.obj) : Prop where
  map : V.Map f V.omega V.omega
  first : V.app f V.empty = V.one
  dbl : ∀ n, V.mem n V.omega → NatAdd V.toSets (V.app f n) (V.app f n) (V.app f (V.succ n))

theorem make_dyadic (V : ZFCModel.{0}) : ∃ f, Dyadic V f := by
  obtain ⟨R,hR⟩ := V.relate V.omega V.omega (V.env V.empty)
    (fun z => NatAdd V.toSets (z 0) (z 0) (z 1)) (codeNatAdd V 0 0 1)
  obtain ⟨g,mg,sel⟩ := select hR (by
    intro n hn
    let a : N V := ⟨n,hn⟩
    exact ⟨_,(a+a).num,plus_spec a a⟩)
  obtain ⟨f,mf,h⟩ := V.iterate mg (show V.mem V.one V.omega from (1 : N V).num)
  refine ⟨f,mf,map_at mf h.1,?_⟩
  intro n hn
  have ht := (mf.2 _ hn).1
  rw [map_at mf (h.2 _ _ _ _ (mf.2 _ hn).2 (mg.2 _ ht).2 rfl)]
  exact sel _ ht

namespace Dyadic

def width (h : Dyadic V f) (m : N V) : N V := ⟨V.app f m.val,(h.map.2 _ m.num).1⟩

theorem start (h : Dyadic V f) : h.width 0 = 1 := N.ext h.first

theorem step (h : Dyadic V f) (m : N V) :
    h.width (m+1) = h.width m + h.width m := by
  apply N.ext
  change V.app f (m+1).val = _
  rw [next_val]
  exact (add_iff (A := h.width m) (B := h.width m)).mp (h.dbl _ m.num)

theorem growth (h : Dyadic V f) (m : N V) : m < h.width m := by
  have ind := V.induct (V.env f)
    (fun z => ∃ w, V.atPair (z 1) (z 0) w ∧ V.mem (z 0) w) (by int16410)
  have alln : ∀ n, V.mem n V.omega → ∃ w, V.atPair f n w ∧ V.mem n w := by
    apply ind
    · exact ⟨_,(h.map.2 _ V.laws.infinity.1.1).2,h.first.symm ▸ (one_iff V.laws _).mpr rfl⟩
    intro n hn ih
    obtain ⟨w,hw,nw⟩ := ih
    let a : N V := ⟨n,hn⟩
    have eq : (h.width a).val = w := map_at h.map hw
    have lt : a < h.width a := N.lt.mpr (eq.symm ▸ nw)
    have s := (step_le.mpr lt).trans_lt (plus_incr (h.width a) ((N.nonneg _).trans_lt lt))
    rw [← h.step] at s
    have ms := N.lt.mp s
    change V.mem (a+1).val (V.app f (a+1).val) at ms
    rw [next_val] at ms
    exact ⟨_,(h.map.2 _ (V.laws.infinity.1.2 _ hn)).2,ms⟩
  obtain ⟨w,hw,mw⟩ := alln _ m.num
  have eq : (h.width m).val = w := map_at h.map hw
  exact N.lt.mpr (eq.symm ▸ mw)

theorem pos (h : Dyadic V f) (m : N V) : 0 < h.width m :=
  (N.nonneg _).trans_lt (h.growth m)

end Dyadic
end
end IU11122
