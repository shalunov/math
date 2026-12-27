import IU11122BinaryRays

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem binary_limit (V : ZFCModel.{0}) (d f : V.obj) : ∃ y, BinaryLimit V d f y := by
  obtain ⟨Q,sq⟩ := signed_pool V
  obtain ⟨y,hy⟩ := V.cut Q (push d (push f (V.env V.omega))) (fun z =>
    ∃ n, V.mem n (z 3) ∧ DyadHit V (z 1) (z 2) n (z 0))
    (D.some ((D.atom V 0 4).both (dDyadHit V 2 3 0 1)))
  refine ⟨y,fun p => (hy p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,h⟩
  exact (sq _).mpr (lessQ_iff.mp h).1

theorem binary_upper (hd : Dyadic V d) (hf : BinaryRun V x f) (lim : BinaryLimit V d f y)
    (m : V.mem p y) (i : N V) :
    LessQ V p (plusQ (digitNum hf i+1) (hd.width i)) := by
  obtain ⟨n,l⟩ := (binary_spec hd hf lim).mp m
  refine lessQ_mono (hd.pos n) (hd.pos i) ?_ l
  rcases le_total n i with h|h
  · exact (nested2 hf hd h).1.trans (mul_le_mul_of_nonneg_right (plus_incr _ N.one_pos).le (hd.pos _).le)
  exact (mul_le_mul_of_nonneg_right (plus_incr _ N.one_pos).le (hd.pos _).le).trans (nested2 hf hd h).2

theorem binary_unit (hd : Dyadic V d) (hf : BinaryRun V x f) (lim : BinaryLimit V d f y) :
    (∀ p, LessQ V p (plusQ 0 1) → V.mem p y) ∧
    (∀ p, V.mem p y → LessQ V p (plusQ 1 1)) := by
  constructor
  · intro p l
    apply (binary_spec hd hf lim).mpr
    exact ⟨0,by rw [digit_start,hd.start];exact l⟩
  intro p m
  have h := binary_upper hd hf lim m 0
  rwa [digit_start,hd.start,zero_add] at h

theorem binary_signed (hd : Dyadic V d) (hf : BinaryRun V x f) (lim : BinaryLimit V d f y) :
    SignedCut V y := by
  obtain ⟨lo,hi⟩ := binary_unit hd hf lim
  have sq : SignedQ V (plusQ 1 1) := sign_plus _ N.one_pos
  refine ⟨⟨minusQ 1 1,lo _ (lessQ_iff.mpr ⟨sign_minus N.one_pos N.one_pos,
    sign_plus _ N.one_pos,lt_mp _ _ _ _⟩)⟩,⟨_,sq,fun h => signed_irr sq (lessQ_iff.mp (hi _ h)).2.2⟩,?_,?_⟩
  · intro p m
    obtain ⟨n,h⟩ := (binary_spec hd hf lim).mp m
    obtain ⟨q,k,l⟩ := lessQ_between h
    exact ⟨(lessQ_iff.mp h).1,q,(binary_spec hd hf lim).mpr ⟨n,l⟩,(lessQ_iff.mp k).2.2⟩
  intro p q hp mq l
  obtain ⟨n,h⟩ := (binary_spec hd hf lim).mp mq
  exact (binary_spec hd hf lim).mpr ⟨n,lessQ_trans (lessQ_iff.mpr ⟨hp,(lessQ_iff.mp h).1,l⟩) h⟩

structure BinaryEval (V : ZFCModel.{0}) (x d S F : V.obj) : Prop where
  dy : Dyadic V d
  signed : ∀ z, V.mem z S ↔ SignedCut V z
  graph : V.Map F x S
  reads : ∀ u, V.mem u x → ∃ f, BinaryRun V u f ∧ BinaryLimit V d f (V.app F u)

theorem build_binary (hd : Dyadic V d) (hs : ∀ z, V.mem z S ↔ SignedCut V z) (x : V.obj) :
    ∃ F, BinaryEval V x d S F := by
  obtain ⟨r,hr⟩ := V.relate x S (push V.omega (push V.empty (V.env d))) (fun z =>
    ∃ f, Path2 V (z 2) (z 3) (z 3) (z 0) f ∧ BinaryLimit V (z 4) f (z 1))
    (by apply D.some;apply D.both <;> first | apply dPath2 | apply dBinaryLimit)
  obtain ⟨F,mF,sel⟩ := select hr (by
    intro u _
    obtain ⟨f,hf⟩ := binary_run V u
    obtain ⟨y,lim⟩ := binary_limit V d f
    exact ⟨y,(hs _).mpr (binary_signed hd hf lim),f,hf,lim⟩)
  exact ⟨F,hd,hs,mF,sel⟩

theorem binary_value_unique (hd : Dyadic V d) (hf : BinaryRun V x f) (lim : BinaryLimit V d f y)
    (hg : BinaryRun V x g) (lim' : BinaryLimit V d g z) : y = z := by
  apply V.laws.ext
  intro p
  rw [binary_spec hd hf lim,binary_spec hd hg lim']
  apply exists_congr
  intro i
  rw [(prefix_iff hf hg i).mp (fun _ _ => Iff.rfl)]

end
end IU11122
