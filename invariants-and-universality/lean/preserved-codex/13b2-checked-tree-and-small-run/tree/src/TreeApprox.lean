import TreeWidths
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

theorem same_at (d : Same V m w u v) (g : V.Map u m (C V)) (h : V.Map v m (C V))
    (p : V.mem i m) : MatchesWord V (V.app u i) (V.app v i) w :=
  d _ _ _ p (g.2 _ p).2 (h.2 _ p).2

theorem clip (g : V.Map u m (C V)) (k : V.mem w V.omega) :
    ∃ y, V.Map y m (C V) ∧ Pad V w y ∧ Same V m w u y := by
  obtain ⟨r,b⟩ := V.relate m (C V) (push u (V.env w))
    (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ V.sub (s 1) (s 3) ∧
      MatchesWord V x (s 1) (s 3)) (by unfold MatchesWord; int16410)
  change V.Rel m (C V) r (fun i y =>
    ∃ x, V.atPair u i x ∧ V.sub y w ∧ MatchesWord V x y w) at b
  obtain ⟨y,h,d⟩ := select b (by
    intro i a
    obtain ⟨_,e,p,t⟩ := restrict_real V (V.app u i) w k
    exact ⟨_,e,_,(g.2 _ a).2,p,t⟩)
  refine ⟨y,h,?_,?_⟩
  · intro i x b
    obtain ⟨_,_,t,_⟩ := d i (pair_domain h b).1
    exact map_at h b ▸ t
  intro i x z a m n
  obtain ⟨_,p,_,t⟩ := d i a
  rw [← (map_at g p).symm.trans (map_at g m),← map_at h n]
  exact t

def Aligned (V : ZFCModel.{0}) (s m u v z : V.obj) :=
  ∃ n w x y, z = Box V s m n w x y ∧ Same V m w u x ∧ Same V m w v y

theorem approx (h : Panel V a B₀ s m u v) (o : Stem V V.omega (C V) s)
    (a₀ : Valid V a) (idx : Index V a f) (c : V.mem s S)
    (n₀ : V.mem n V.omega) (l₀ : V.mem l V.omega) :
    ∃ w x y, V.sub l w ∧ Frame V V.omega (C V) S a f B₀ s m n w x y ∧
      Same V m w u x ∧ Same V m w v y := by
  obtain ⟨m₀,g,k,inj,p,d⟩ := h
  obtain ⟨w,w₀,wn,wl,h₁,h₂⟩ := enough_bits a₀ idx n₀ m₀ g l₀
  obtain ⟨x,r,e,b⟩ := clip g w₀
  obtain ⟨y,t,j,z⟩ := clip k w₀
  refine ⟨_,_,_,wl,⟨c,m₀,n₀,w₀,wn,r,t,e,j,?_,?_,?_⟩,b,z⟩
  · intro i l x' a c s' t'
    apply (distinct_map g).mp inj i l a c
    exact h₁ _ _ a c (chain (b _ _ _ a (g.2 _ a).2 s') (turn (b _ _ _ c (g.2 _ c).2 t')))
  · intro i x' y' q r' j' a q₁ q₂ q₃ q₄ q₅ q₆
    have eq := h₂ i q r' j' a q₃ q₄ q₅ (chain (b _ _ _ a (g.2 _ a).2 q₁) q₆)
    have m := (g.2 i a).2
    rw [eq] at m
    exact shrink (turn (z _ _ _ a (p i q r' a m q₃) q₂)) wn
  intro i K a b' c'
  obtain ⟨a',s'⟩ := d i K a b' c'
  refine ⟨a',?_⟩
  intro w h
  obtain ⟨i',p',q',v',e',j',no⟩ := s' w
  exact ⟨_,_,_,v',(r.2 _ v').2,(t.2 _ v').2,fun h' =>
    no (stable o h (turn (shrink (b _ _ _ v' e' (r.2 _ v').2) wn))
      (turn (shrink (z _ _ _ v' j' (t.2 _ v').2) wn)) h')⟩

end IU13B2.Dyadic.InternalTree
