import IU13BModelDirac
import IU13BModelSquare
import CountableFamilies16410
import Iteration16410

/-! Countable internal families in the membership language. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A B X Y I s t b : M.obj}

theorem small_one {x : M.obj} (h : ∀ a, M.mem a A → a = x) : M.AtMost A M.omega := by
  obtain ⟨r,H⟩ := M.relate A M.omega (M.env x) (fun a => a 0 = a 0) (by int16410)
  exact disjoint_codes H (fun _ _ => ⟨_,M.laws.infinity.1.1,rfl⟩)
    (fun _ _ _ p q _ _ _ => (h _ p).trans (h _ q).symm)

theorem small_add (h : M.AtMost A M.omega) (x : M.obj) :
    ∃ E, M.AtMost E M.omega ∧ ∀ y, M.mem y E ↔ M.mem y A ∨ y = x := by
  let E := M.sUnion (M.pair A (M.singleton x))
  have p (y) : M.mem y E ↔ M.mem y A ∨ y = x := by
    unfold E
    rw [M.laws.union_spec]
    constructor
    · rintro ⟨Z,m,n⟩
      rcases (M.laws.pair_spec _ _ _).mp m with e|e <;> subst Z
      · exact .inl n
      · exact .inr (((M.laws.pair_spec _ _ _).mp n).elim id id)
    · rintro (a|rfl)
      · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),a⟩
      · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  obtain ⟨f,hf,hi⟩ := h
  obtain ⟨r,H⟩ := M.relate E (M.succ M.omega) (push f (push x (M.env M.omega)))
    (fun a => M.atPair (a 2) (a 0) (a 1) ∨ (a 0 = a 3 ∧ a 1 = a 4)) (by int16410)
  change M.Rel E (M.succ M.omega) r (fun y i => M.atPair f y i ∨ (y = x ∧ i = M.omega)) at H
  refine ⟨E,trans (disjoint_codes H ?_ ?_) (add_one (fun _ a => a)),p⟩
  · intro y hy
    rcases (p y).mp hy with m|m
    · exact ⟨_,(M.mem_succ _ _).mpr (.inl (hf.2 _ m).1),.inl (hf.2 _ m).2⟩
    · exact ⟨_,(M.mem_succ _ _).mpr (.inr rfl),.inr ⟨m,rfl⟩⟩
  · rintro u v z _ _ _ (a|⟨a,rfl⟩) (c|⟨c,e⟩)
    · exact hi _ _ (pair_domain hf a).1 (pair_domain hf c).1 ((map_at hf a).trans (map_at hf c).symm)
    · exact (not_self M M.omega (e ▸ (pair_domain hf a).2)).elim
    · exact (not_self M M.omega (pair_domain hf c).2).elim
    · exact a.trans c.symm

theorem small_union {r : M.obj} {P : M.obj → M.obj → Prop}
    (h : M.Rel I X r P) (hi : M.AtMost I M.omega)
    (hs : ∀ i, M.mem i I → ∀ D, (∀ x, M.mem x D ↔ M.mem x X ∧ P i x) → M.AtMost D M.omega) :
    ∃ E, M.AtMost E M.omega ∧ ∀ x, M.mem x E ↔ M.mem x X ∧ ∃ i, M.mem i I ∧ P i x := by
  obtain ⟨E,e⟩ := M.cut X (push I (M.env r))
    (fun a => ∃ i, M.mem i (a 1) ∧ M.atPair (a 2) i (a 0)) (by int16410)
  change ∀ x, M.mem x E ↔ M.mem x X ∧ ∃ i, M.mem i I ∧ M.atPair r i x at e
  refine ⟨E,cover_bound (r := r) ⟨M.omega_card,.inl rfl⟩ hi (fun _ m => ((e _).mp m).2) ?_,?_⟩
  · intro i m D d
    apply hs i m D
    intro x
    rw [d,e]
    exact ⟨fun a => ⟨a.1.1,(h.2 _ _ m a.1.1).mp a.2⟩,fun a =>
      let z := (h.2 _ _ m a.1).mpr a.2
      ⟨⟨a.1,i,m,z⟩,z⟩⟩
  · intro x
    rw [e]
    exact and_congr_right fun hx => exists_congr fun i => and_congr_right fun m => h.2 _ _ m hx

theorem small_image {r : M.obj} {P : M.obj → M.obj → Prop}
    (h : M.Rel I X r P) (hi : M.AtMost I M.omega)
    (hs : ∀ i, M.mem i I → ∀ x y, M.mem x X → M.mem y X → P i x → P i y → x = y) :
    ∃ E, M.AtMost E M.omega ∧ ∀ x, M.mem x E ↔ M.mem x X ∧ ∃ i, M.mem i I ∧ P i x := by
  refine small_union h hi ?_
  intro i m D d
  by_cases q : ∃ x, M.mem x D
  · obtain ⟨x,hx⟩ := q
    exact small_one (x := x) fun y hy => hs _ m _ _ ((d _).mp hy).1 ((d _).mp hx).1
      ((d _).mp hy).2 ((d _).mp hx).2
  · exact small_one (x := D) fun y hy => (q ⟨y,hy⟩).elim

theorem small_pair (x y : M.obj) : M.AtMost (M.pair x y) M.omega := by
  have h : M.AtMost (M.singleton x) M.omega :=
    small_one (x := x) fun _ m => ((M.laws.pair_spec _ _ _).mp m).elim id id
  obtain ⟨E,e,q⟩ := small_add h y
  exact ZFCModel.trans (sub_bound (a := M.pair x y) (b := E) fun z hz => (q _).mpr
    (((M.laws.pair_spec _ _ _).mp hz).imp (fun a => (M.laws.pair_spec _ _ _).mpr (.inl a)) id)) e

theorem join_small (h : M.AtMost A M.omega) (k : M.AtMost B M.omega) :
    ∃ E, M.AtMost E M.omega ∧ ∀ y, M.mem y E ↔ M.mem y A ∨ M.mem y B := by
  let J := M.pair A B
  obtain ⟨r,H⟩ := M.relate J (M.sUnion J) (M.env J) (fun a => M.mem (a 1) (a 0)) (by int16410)
  obtain ⟨E,he,e⟩ := small_union H (small_pair A B) (fun i m D d =>
    ZFCModel.trans (sub_bound (a := D) (b := i) fun _ n => ((d _).mp n).2)
      (((M.laws.pair_spec _ _ _).mp m).elim (fun a => a.symm ▸ h) (fun a => a.symm ▸ k)))
  refine ⟨E,he,fun y => (e _).trans ?_⟩
  constructor
  · rintro ⟨_,i,m,n⟩
    rcases (M.laws.pair_spec _ _ _).mp m with rfl|rfl
    · exact .inl n
    · exact .inr n
  · intro a
    have w : ∃ i, M.mem i J ∧ M.mem y i :=
      a.elim (fun m => ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),m⟩)
        fun m => ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),m⟩
    exact ⟨(M.laws.union_spec _ _).mpr w,w⟩

end IU13B.ModelBT.Line.Lz
