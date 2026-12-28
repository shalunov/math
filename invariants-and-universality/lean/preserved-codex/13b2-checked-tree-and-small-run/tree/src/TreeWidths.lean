import TreeCoding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

def Index (V : ZFCModel.{0}) (a f : V.obj) :=
  ∃ A, V.Map a A (C V) ∧ V.Map f A V.omega ∧ V.InjOn f A

theorem indices (h : Valid V a) : ∃ f, Index V a f := by
  obtain ⟨A,⟨f,g,k⟩,_,m⟩ := asMap h
  exact ⟨f,A,m,g,k⟩

theorem trim_index (val : Valid V a) (h : Index V a f) (n₀ : V.mem n V.omega) :
    ∃ B, FiniteSet V B ∧ V.sub B (C V) ∧
      ∀ x y j, V.atPair a x y → V.atPair f x j → V.mem j n → V.mem x B := by
  obtain ⟨A,b,g,d⟩ := h
  obtain ⟨B,e⟩ := V.cut A (push f (V.env n))
    (fun s => ∃ j, V.atPair (s 1) (s 0) j ∧ V.mem j (s 2)) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i A ∧ ∃ j, V.atPair f i j ∧ V.mem j n at e
  obtain ⟨r,k⟩ := V.relate B n (V.env f)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel B n r (V.atPair f) at k
  refine ⟨B,finite_of_le (disjoint_codes k ?_ ?_) n₀,?_,fun x y j p q u =>
    (e _).mpr ⟨(pair_domain b p).1,j,q,u⟩⟩
  · intro x m
    obtain ⟨_,j,q,u⟩ := (e x).mp m
    exact ⟨_,u,q⟩
  · exact fun _ _ _ i j _ a b => d _ _ ((e _).mp i).1 ((e _).mp j).1
      ((map_at g a).trans (map_at g b).symm)
  intro x m
  have k := ((e x).mp m).1
  exact (inputs (p := a) val (b.2 _ k).2).1

theorem enough_bits (val : Valid V a) (h : Index V a f) (n₀ : V.mem n V.omega)
    (m₀ : V.mem m V.omega) (g : V.Map u m (C V)) (l₀ : V.mem l V.omega) :
    ∃ w, V.mem w V.omega ∧ V.sub n w ∧ V.sub l w ∧
      (∀ i j, V.mem i m → V.mem j m → MatchesWord V (V.app u i) (V.app u j) w →
        V.app u i = V.app u j) ∧
      ∀ i x y j, V.mem i m → V.atPair a x y → V.atPair f x j → V.mem j n →
        MatchesWord V (V.app u i) x w → V.app u i = x := by
  obtain ⟨B,b,s,k⟩ := trim_index val h n₀
  obtain ⟨J,d⟩ := V.cut (C V) (push m (V.env u))
    (fun r => ∃ i, V.mem i (r 1) ∧ V.atPair (r 2) i (r 0)) (by int16410)
  have atJ (i) (e : V.mem i m) := (d _).mpr ⟨(g.2 _ e).1,i,e,(g.2 _ e).2⟩
  have r : V.Map u m J := ⟨g.1,fun i e => ⟨atJ i e,(g.2 _ e).2⟩⟩
  have o : V.Onto u m J := by
    intro x a
    obtain ⟨_,i,e,w⟩ := (d _).mp a
    exact ⟨_,e,map_at g w⟩
  obtain ⟨y,c,j⟩ := separate (finite_union (finite_of_le (Fragment.size_of_range r o) m₀) b)
    (fun _ e => ((union_iff _ _ _ _).mp e).elim (fun a => ((d _).mp a).1) (s _))
  obtain ⟨_,i,p,q⟩ := larger n₀ l₀
  obtain ⟨w,e,t,v⟩ := larger c i
  have old (x) (a : V.mem x B) := (union_iff V J B x).mpr (.inr a)
  have new (x) (a : V.mem x m) := (union_iff V J B _).mpr (.inl (atJ x a))
  exact ⟨w,e,down p v,down q v,
    fun _ _ a b h => j _ _ (new _ a) (new _ b) (shrink h t),
    fun _ _ _ _ a b c d h => j _ _ (new _ a) (old _ (k _ _ _ b c d)) (shrink h t)⟩

end IU13B2.Dyadic.InternalTree
