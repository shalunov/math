import IU11121Compact
/-! Finite cardinality in the ground model. All sizes are literal
members of its omega, including nonstandard natural numbers. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}

theorem no_shrink (V : ZFCModel.{0}) {n : V.obj} (hn : V.mem n V.omega) :
    ¬ V.AtMost (V.succ n) n := by
  have induction := V.induct (V.env V.omega)
    (fun s => ∀ m, m = V.succ (s 0) → ¬ V.AtMost m (s 0)) (by sets16410)
  have h : ∀ l, V.mem l V.omega → ∀ m, m = V.succ l → ¬ V.AtMost m l := by
    apply induction
    · rintro _ rfl ⟨_,m,_⟩
      exact V.laws.empty_spec _ (m.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).1
    intro l _ ih d e
    change d = V.succ (V.succ l) at e
    subst d
    rintro ⟨f,m,inj⟩
    have last := (V.mem_succ (V.succ l) (V.succ l)).mpr (.inr rfl)
    have inD (z) (hz : V.mem z (V.succ l)) :=
      (V.mem_succ (V.succ l) z).mpr (.inl hz)
    obtain ⟨R,hR⟩ := V.relate (V.succ l) l (push f (push l (V.env (V.succ l))))
      (fun s => V.atPair (s 2) (s 0) (s 1) ∨
        (V.atPair (s 2) (s 0) (s 3) ∧ V.atPair (s 2) (s 4) (s 1))) (by int16410)
    change V.Rel (V.succ l) l R (fun a b =>
      V.atPair f a b ∨ (V.atPair f a l ∧ V.atPair f (V.succ l) b)) at hR
    apply ih _ rfl
    apply disjoint_codes hR
    · intro z hz
      have h := m.2 _ (inD z hz)
      rcases (V.mem_succ _ _).mp h.1 with s|s
      · exact ⟨_,s,.inl h.2⟩
      have b := ((V.mem_succ _ _).mp (m.2 _ last).1).resolve_right (fun t =>
        not_self V _ (inj _ _ (inD z hz) last (s.trans t.symm) ▸ hz))
      exact ⟨_,b,.inr ⟨s ▸ h.2,(m.2 _ last).2⟩⟩
    · rintro z w y hz hw _ (p|⟨p,q⟩) (a|⟨a,b⟩)
      · exact inj _ _ (inD z hz) (inD w hw) ((map_at m p).trans (map_at m a).symm)
      · exact (not_self V _ (inj _ _ (inD z hz) last ((map_at m p).trans (map_at m b).symm) ▸ hz)).elim
      · exact (not_self V _ (inj _ _ (inD w hw) last ((map_at m a).trans (map_at m q).symm) ▸ hw)).elim
      · exact inj _ _ (inD z hz) (inD w hw) ((map_at m p).trans (map_at m a).symm)
  exact h _ hn _ rfl

theorem num_card (V : ZFCModel.{0}) {n : V.obj} (hn : V.mem n V.omega) : V.Card n := by
  have o := ord_mem (M := V) V.omega_ord hn
  refine ⟨o,?_⟩
  intro i hi eq
  have sub : V.sub (V.succ i) n := fun z h =>
    ((V.mem_succ _ _).mp h).elim (o.1 _ hi _) (fun e => e.symm ▸ hi)
  exact no_shrink V (V.omega_ord.1 _ hn _ hi) (ZFCModel.trans (sub_bound sub) (sym_bound eq))

theorem finite_of_bound (h : V.AtMost a b) (hb : FiniteSet V b) : FiniteSet V a := by
  obtain ⟨n,hn,e⟩ := hb
  obtain ⟨d,o,t⟩ := V.laws.choice a
  refine ⟨d,?_,t⟩
  rcases ord_compare (M := V) o V.omega_ord with s|k
  · exact (smaller V.omega_card hn (ZFCModel.trans (sub_bound s)
      (ZFCModel.trans (sym_bound t) (ZFCModel.trans h (small_of_equinum e))))).elim
  exact k

theorem finite_num (V : ZFCModel.{0}) {n : V.obj} (h : V.mem n V.omega) : FiniteSet V n :=
  ⟨_,h,antisymm (V.refl_bound _) (V.refl_bound _)⟩

open scoped Classical in
noncomputable def size (V : ZFCModel.{0}) (a : V.obj) : V.obj :=
  if h : FiniteSet V a then h.choose else V.empty

theorem size_spec (ha : FiniteSet V a) : V.mem (size V a) V.omega ∧ V.Equinum a (size V a) := by
  unfold size
  rw [dite_eq_left ha]
  exact ha.choose_spec

theorem count_le (ha : FiniteSet V a) (hb : FiniteSet V b) :
    V.AtMost a b ↔ V.sub (size V a) (size V b) := by
  obtain ⟨na,ea⟩ := size_spec ha
  obtain ⟨nb,eb⟩ := size_spec hb
  constructor
  · intro h
    rcases ord_compare (M := V) (num_card V nb).1 (num_card V na).1 with s|s
    · exact s
    exact (smaller (num_card V na) s
      (ZFCModel.trans (sym_bound ea) (ZFCModel.trans h (small_of_equinum eb)))).elim
  · exact fun s => ZFCModel.trans (small_of_equinum ea)
      (ZFCModel.trans (sub_bound s) (sym_bound eb))

theorem count_eq (ha : FiniteSet V a) (hb : FiniteSet V b) :
    V.Equinum a b ↔ size V a = size V b := by
  constructor
  · exact fun e => sub_eq (V := V) ((count_le ha hb).mp (small_of_equinum e))
      ((count_le hb ha).mp (sym_bound e))
  · intro e
    exact antisymm ((count_le ha hb).mpr (fun _ h => e ▸ h))
      ((count_le hb ha).mpr fun _ h => e.symm ▸ h)

theorem count_eq_num (ha : FiniteSet V a) (hn : V.mem n V.omega) (eq : V.Equinum a n) :
    size V a = n := by
  have spec := size_spec ha
  rcases V.omega_ord.2.2 _ _ spec.1 hn with e|l|r
  · exact e
  · exact (smaller (num_card V hn) l
      (ZFCModel.trans (sym_bound eq) (small_of_equinum spec.2))).elim
  · exact (smaller (num_card V spec.1) r
      (ZFCModel.trans (sym_bound spec.2) (small_of_equinum eq))).elim

end IU11121.ProductSpace
