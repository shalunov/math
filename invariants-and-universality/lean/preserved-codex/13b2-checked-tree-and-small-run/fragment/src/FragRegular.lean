import FragHereditary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

theorem infinite_sub (h : V.InfiniteCard k) : V.sub V.omega k :=
  h.2.elim (fun e _ m => e.symm ▸ m) (h.1.1.1 _)

theorem union_bound (h : V.InfiniteCard k) (p : V.AtMost A k) (q : V.AtMost B k) :
    V.AtMost (V.sUnion (V.pair A B)) k := by
  let U := V.sUnion (V.pair A B)
  obtain ⟨r,t⟩ := V.relate (V.pair A B) U (V.env A)
    (fun s => V.mem (s 1) (s 0)) (by int16410)
  change V.Rel (V.pair A B) U r (fun a x => V.mem x a) at t
  refine cover_bound (r := r) h (ZFCModel.trans (Cross.pair_count V A B)
    (sub_bound (infinite_sub h))) ?_ ?_
  · intro x hx
    obtain ⟨y,hy,e⟩ := (V.laws.union_spec _ _).mp hx
    exact ⟨_,hy,(t.2 _ _ hy hx).mpr e⟩
  intro y hy W b
  have s : V.sub W y := by
    intro x hx
    obtain ⟨u,v⟩ := (b _).mp hx
    exact (t.2 _ _ hy u).mp v
  exact ZFCModel.trans (sub_bound s)
    (((V.laws.pair_spec _ _ _).mp hy).elim (fun e => e.symm ▸ p) (fun e => e.symm ▸ q))

theorem combine (p : V.isTrans A) (q : V.isTrans B) : V.isTrans (V.sUnion (V.pair A B)) := by
  intro x hx y hy
  exact (union_iff _ _ _ _).mpr (((union_iff _ _ _ _).mp hx).imp
    (fun t => p _ t _ hy) (fun t => q _ t _ hy))

theorem universe_above (V : ZFCModel.{0}) (a : V.obj) :
    ∃ k χ H, Universe V k χ H ∧ V.mem a H ∧ V.mem V.omega H := by
  obtain ⟨T,h,x⟩ := ground_transitive_cover V (V.pair a V.omega)
  have m := h _ x _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have u := h _ x _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨b,ob,e⟩ := V.laws.choice T
  obtain ⟨k,c,d,_⟩ := initial ob
  have small := ZFCModel.trans (small_of_equinum e) (small_of_equinum d)
  have inf : V.InfiniteCard k := by
    refine ⟨c,?_⟩
    rcases ord_compare V.omega_ord c.1 with s|l
    · rcases ord_compare c.1 V.omega_ord with v|a
      · exact .inl (V.laws.ext _ _ fun x => ⟨s x,v x⟩)
      exact (smaller V.omega_card a (ZFCModel.trans (sub_bound (h _ u)) small)).elim
    exact .inr l
  obtain ⟨χ,n⟩ := boundary inf
  obtain ⟨H,w,_⟩ := rank_stage_exists V k
  have z : Universe V k χ H := ⟨inf,n,regular inf n,fun y => (w y).trans stage_iff⟩
  exact ⟨_,_,_,z,(z.member _).mpr ⟨_,h,m,small⟩,(z.member _).mpr ⟨_,h,u,small⟩⟩

theorem Universe.subset_member (h : Universe V k χ H) (t : V.isTrans T)
    (c : V.AtMost T k) (s : V.sub x T) : V.mem x H := by
  apply (h.member x).mpr
  refine ⟨V.adjoin T x,?_,(V.adjoin_iff _ _ _).mpr (.inr rfl),?_⟩
  · intro y hy z hz
    apply (V.adjoin_iff _ _ _).mpr
    rcases (V.adjoin_iff _ _ _).mp hy with m|rfl
    · exact .inl (t _ m _ hz)
    exact .inl (s _ hz)
  exact union_bound h.infinite c (ZFCModel.trans (Cross.single_count V x)
    (sub_bound (infinite_sub h.infinite)))

theorem Universe.pair (h : Universe V k χ H) (p : V.mem x H) (q : V.mem y H) :
    V.mem (V.pair x y) H := by
  obtain ⟨A,a,l,m⟩ := (h.member _).mp p
  obtain ⟨B,b,u,v⟩ := (h.member _).mp q
  apply h.subset_member (combine a b) (union_bound h.infinite m v)
  intro z hz
  apply (union_iff V A B z).mpr
  rcases (V.laws.pair_spec _ _ _).mp hz with rfl|rfl
  · exact .inl l
  · exact .inr u

theorem Universe.ordered (h : Universe V k χ H) (p : V.mem x H) (q : V.mem y H) :
    V.mem (V.ordered x y) H := h.pair (h.pair p p) (h.pair p q)

end IU13B2.Dyadic.Fragment
