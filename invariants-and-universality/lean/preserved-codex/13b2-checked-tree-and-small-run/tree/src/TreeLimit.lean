import TreeTape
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

theorem single_valued (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (k : At V b s m n w u v) (c : Thread V false b s m p) : Distinct V m p := by
  have r := frame h g k
  intro i j z mi mj a a'
  have b := same_at (inputs_exact h g k c) c.1 r.inputs mi
  have b' := same_at (inputs_exact h g k c) c.1 r.inputs mj
  rw [map_at c.1 a] at b
  rw [map_at c.1 a'] at b'
  exact (distinct_map r.inputs).mp r.distinct i j mi mj
    (bits_eq (r.padX _ _ (r.inputs.2 _ mi).2) (r.padX _ _ (r.inputs.2 _ mj).2)
      (chain (turn b) b'))

theorem consistent_limit (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (k : At V b s m n w u v) (c : Thread V false b s m p) (d : Thread V true b s m q)
    (idx : Index V a f) :
    CollisionFree V a m p q := by
  obtain ⟨A,e,y,_⟩ := idx
  intro i x t mi z l
  have j := (pair_domain e l).1
  obtain ⟨j₀,code⟩ := y.2 _ j
  obtain ⟨v₀,o⟩ := d.1.2 _ mi
  suffices V.app q i = t by rwa [this] at o
  apply V.laws.ext
  intro r
  by_cases r₀ : V.mem r V.omega
  · obtain ⟨a',k',c',d'⟩ := larger (V.laws.infinity.1.2 _ r₀) (V.laws.infinity.1.2 _ j₀)
    obtain ⟨n',w',x',y',a₁,t₁⟩ := unbounded h g k k'
    have qr := frame h g a₁
    have mr := t₁ _ (c' _ ((V.mem_succ _ _).mpr (.inr rfl)))
    have h₁ := qr.agrees _ _ _ _ _ _ mi (qr.inputs.2 _ mi).2 (qr.labels.2 _ mi).2 l code
      (t₁ _ (d' _ ((V.mem_succ _ _).mpr (.inr rfl))))
      (turn (inputs_exact h g a₁ c i _ _ mi z (qr.inputs.2 _ mi).2))
    exact ((labels_exact h g a₁ d) _ _ _ mi o (qr.labels.2 _ mi).2 _ (qr.longer _ mr)).trans
      (h₁ _ mr)
  exact ⟨fun m => (r₀ (((V.laws.power_spec _ _).mp v₀) _ m)).elim,
    fun m => (r₀ (((V.laws.power_spec _ _).mp (pair_domain e l).2) _ m)).elim⟩

theorem refuses_limit (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (k : At V b s m n w u v) (c : Thread V false b s m p) (d : Thread V true b s m q)
    (valid : StemCode.ValidStems W S) (sub : V.sub B₀ W.Q) :
    Refused V V.omega (C V) a B₀ s m p q := by
  rintro t K _ y rfl
  have r := frame h g k
  refine ⟨(r.reject t K _ y rfl).1,?_⟩
  intro a
  obtain ⟨l,o,l₁⟩ := short_exists (W := W) ((stock_pair W t K).mp (sub _ y)).1
  obtain ⟨n',w',x',y',a₁,t₁⟩ := unbounded h g k o
  have z := frame h g a₁
  have short : Short V t n' := fun i j X Y e =>
    ⟨down (l₁ _ _ _ _ e).1 t₁,down (l₁ _ _ _ _ e).2 t₁⟩
  obtain ⟨i,x,b₁,m,b₂,b₃,t₂⟩ := (z.reject t K _ y rfl).2 a short
  have h₀ := ((valid _).mp r.stem).2
  exact ⟨_,_,_,m,(c.1.2 _ m).2,(d.1.2 _ m).2,fun w =>
    t₂ (stable h₀ short (shrink ((inputs_exact h g a₁ c) _ _ _ m (c.1.2 _ m).2 b₂) z.longer)
      (shrink ((labels_exact h g a₁ d) _ _ _ m (d.1.2 _ m).2 b₃) z.longer) w)⟩

theorem limit_panel (h : Search V S a f B₀ T E) (g : Branch V T E b)
    (k : At V b s m n w u v) (c : Thread V false b s m p) (d : Thread V true b s m q)
    (valid : StemCode.ValidStems W S) (sub : V.sub B₀ W.Q) (idx : Index V a f) :
    Panel V a B₀ s m p q :=
  ⟨(frame h g k).arity,c.1,d.1,single_valued h g k c,consistent_limit h g k c d idx,
    refuses_limit h g k c d valid sub⟩

end IU13B2.Dyadic.InternalTree
