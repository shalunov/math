import DyaLayer

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {s t i k l j H f : V.obj}

def Span (V : ZFCModel.{0}) (o c s l : V.obj) :=
  (∀ i, V.mem i l → ∃ k, V.mem k o ∧ Term V o c s i k) ∧
  ∀ i, V.mem i o → ∀ k, V.mem k o → ∀ a, V.mem a c → ∀ b, V.mem b c →
    Row V s i k a b → V.mem i l

theorem dSpan (V : ZFCModel.{0}) (o c s l : Nat) :
    V.D (fun a => Span V (a o) (a c) (a s) (a l)) := by
  unfold Span
  repeat first | apply dTerm | apply dRow | apply D.atom | apply D.both | apply D.some
               | apply D.every | apply D.imp

theorem merge_family {X W : V.obj} (w : Family V X W) (a : V.mem s W) (b : V.mem t W) :
    V.mem (V.sUnion (V.pair s t)) W := by
  obtain ⟨u,p⟩ := (w _).mp a
  obtain ⟨v,q⟩ := (w _).mp b
  exact (w _).mpr ⟨fun x h => ((union_iff _ _ _ _).mp h).elim (u x) (v x),finite_union p q⟩

theorem append_term (A : Stock V) (m : V.Map f (C V) (C V))
    (hs : V.mem s A.stems) (hH : V.mem H A.hands) (hi : V.mem i V.omega)
    (old : Span V V.omega (C V) s i) :
    ∃ u, V.mem u A.stems ∧ Span V V.omega (C V) u (V.succ i) ∧
      Compare V V.omega (C V) f u H s H := by
  obtain ⟨sub,sm⟩ := (A.handsets _).mp hH
  obtain ⟨k,hk,d,least⟩ := least_width sm sub m i
  obtain ⟨t,r,w⟩ := word_table d
  obtain ⟨B,hB,rows⟩ := layer A hi hk r
  let u := V.sUnion (V.pair s B)
  have cell (j l a b : V.obj) : Row V u j l a b ↔ Row V s j l a b ∨
      j = i ∧ l = k ∧ V.atPair t a b :=
    (union_iff V s B _).trans (or_congr Iff.rfl (rows _ _ _ _))
  refine ⟨u,merge_family A.stemsets hs hB,⟨?_,?_⟩,?_,fun _ e => e,?_⟩
  · intro j hj
    rcases (V.mem_succ _ _).mp hj with e|e
    · obtain ⟨l,hl,term⟩ := old.1 j e
      have ne : j ≠ i := fun h => not_self V i (h ▸ e)
      refine ⟨l,hl,?_⟩
      simp only [Term,cell,ne,false_and,or_false]
      exact term
    · subst j
      refine ⟨k,hk,layer_term hi hk r w least ?_⟩
      intro l a b hl ha hb
      rw [cell]
      exact ⟨fun h => (h.resolve_left (fun z => not_self V _ (old.2 _ hi _ hl _ ha _ hb z))).2,
        fun z => .inr ⟨rfl,z⟩⟩
  · intro j hj l hl a ha b hb z
    apply (V.mem_succ _ _).mpr
    exact ((cell _ _ _ _).mp z).imp (old.2 _ hj _ hl _ ha _ hb) (fun v => v.1)
  · exact fun _ h => (union_iff _ _ _ _).mpr (.inl h)
  · intro x hx
    obtain ⟨b,e⟩ := m.2 x (sub _ hx)
    refine ⟨_,b,e,?_⟩
    rintro j _ no y hy ⟨_,l,hl,a,ha,z,p⟩
    rcases (cell _ _ _ _).mp z with q|⟨rfl,rfl,q⟩
    · exact (no ⟨y,hy,hy,l,hl,a,ha,q,p⟩).elim
    · rw [← map_at r q]
      exact w _ ((V.laws.power_spec _ _).mp (pair_domain r q).1) _ _ hx e p

theorem grow (A : Stock V) (m : V.Map f (C V) (C V)) (h : PairOK A s H)
    (j : V.obj) (hj : V.mem j V.omega) :
    ∃ u, PairOK A u H ∧ Compare V V.omega (C V) f u H s H ∧
      ∃ l, V.mem l V.omega ∧ Span V V.omega (C V) u l ∧ V.sub j l := by
  obtain ⟨l,hl,t⟩ := h.2.2
  have base : Span V V.omega (C V) s l := t
  have r := refl_compare A m h
  have run : ∀ n, V.mem n V.omega → V.sub l n →
      ∃ u, V.mem u A.stems ∧ Span V V.omega (C V) u n ∧
        Compare V V.omega (C V) f u H s H := by
    refine V.induct (push l (push A.stems (push V.omega (push (C V) (push f (push H (V.env s)))))))
      (fun a => V.sub (a 1) (a 0) → ∃ u, V.mem u (a 2) ∧ Span V (a 3) (a 4) u (a 0) ∧
        Compare V (a 3) (a 4) (a 5) u (a 6) (a 7) (a 6))
      (by repeat first | apply dCompare | apply dSpan | apply D.sub | apply D.atom | apply D.imp
                       | apply D.some | apply D.both) ?_ ?_
    · change V.sub l V.empty → ∃ u, V.mem u A.stems ∧ Span V V.omega (C V) u V.empty ∧
        Compare V V.omega (C V) f u H s H
      intro b
      have e : l = V.empty := V.laws.ext _ _ (fun x => ⟨b x,fun g => (V.laws.empty_spec x g).elim⟩)
      exact ⟨s,h.1,e ▸ base,r⟩
    · intro n hn ih b
      change V.sub l (V.succ n) at b
      change V.sub l n → ∃ u, V.mem u A.stems ∧ Span V V.omega (C V) u n ∧
          Compare V V.omega (C V) f u H s H at ih
      by_cases p : V.mem n l
      · have e : l = V.succ n := V.laws.ext _ _ (fun x =>
          ⟨b x,fun g => ((V.mem_succ _ _).mp g).elim (V.omega_ord.2.1 _ hl _ p x)
            (fun e => e.symm ▸ p)⟩)
        exact ⟨s,h.1,show Span V V.omega (C V) s (V.succ n) from e ▸ base,r⟩
      obtain ⟨u,hu,w,d⟩ := ih (fun x e =>
        ((V.mem_succ _ _).mp (b x e)).resolve_right (fun z => p (z ▸ e)))
      obtain ⟨v,hv,y,k⟩ := append_term A m hu h.2.1 hn w
      exact ⟨v,hv,y,trans_compare m ⟨_,V.laws.infinity.1.2 _ hn,y⟩ k d⟩
  by_cases p : V.sub j l
  · exact ⟨s,h,r,l,hl,base,p⟩
  have a : V.sub l j := by
    rcases V.omega_ord.2.2 _ _ hl hj with e|e|e
    · exact e ▸ (show V.sub l l from fun _ g => g)
    · exact V.omega_ord.2.1 _ hj _ e
    · exact (p (V.omega_ord.2.1 _ hl _ e)).elim
  obtain ⟨u,hu,w,d⟩ := run _ hj a
  exact ⟨u,⟨hu,h.2.1,j,hj,w⟩,d,j,hj,w,fun _ g => g⟩

end IU13B2.Dyadic
