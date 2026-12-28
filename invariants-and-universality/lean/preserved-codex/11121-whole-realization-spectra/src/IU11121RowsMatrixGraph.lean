import IU11121RowsJointOrder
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def MatrixGraph (V : ZFCModel.{0}) (N d C J F r h : V.obj) :=
  ∀ u x y z, V.Map u J V.two → DigitWord V N V.omega x → CodesDigits V d C V.omega x u →
    V.Map y V.omega V.two → MatrixValue V F x y → V.Map z V.omega V.two →
    (∀ i, V.mem i J → V.app z (V.app r i) = V.app u i) → V.app h z = y

theorem matrix_graph (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bk : DigitBook V N d C) (dom : BitDomain V d V.omega J)
    (mat : StarMatrix V N F) (mr : V.Map r J V.omega) (inj : V.InjOn r J)
    (sy : Data V V.omega Y b c g μ) :
    ∃ h, Meas V.toSets Y b Y b h ∧ MatrixGraph V N d C J F r h := by
  obtain ⟨X,B,D₀,G,ν,law⟩ := Data.for_bits V J
  obtain ⟨p,ln⟩ := lens_of law.alg.1 sy.alg.1 mr inj
  obtain ⟨q,mq,rd⟩ := matrix_map std sc bk dom law sy.alg mat
  obtain ⟨h,mh,ev⟩ := measurable_follow (ln.meas sy law) mq
  refine ⟨h,mh,?_⟩
  intro u x y z mu _ xu my vy mz e
  have a := (sy.alg.1 _).mpr mz
  have eq := V.map_ext ((law.alg.1 _).mp (ln.mp.2 _ a).1) mu
    (fun _ m => (ln.view _ a _ m).trans (e _ m))
  rw [ev _ a,eq,rd _ _ _ ((law.alg.1 _).mpr mu) ((sy.alg.1 _).mpr my) xu vy]

theorem BaseChange.stream (h : BaseChange V W ι) (mx : V.Map x V.omega V.two) :
    W.Map (ι x) W.omega W.two := h.omega ▸ h.bits mx

theorem BaseChange.star (h : BaseChange V W ι) (sc : Scale V.toSets Φ N)
    (mat : StarMatrix V N F) : StarMatrix W (ι N) (ι F) := by
  obtain ⟨S,mf⟩ := mat.1
  refine ⟨⟨_,h.omega ▸ h.map mf⟩,?_⟩
  intro i mi
  obtain ⟨t,mt,rfl⟩ := h.naturals mi
  rw [h.app mf mt,h.app sc.2.1 mt]
  exact h.bits (mat.2 _ mt)

theorem BaseChange.output (h : BaseChange V W ι) (mat : StarMatrix V N F)
    (dx : DigitWord V N V.omega x) (my : V.Map y V.omega V.two)
    (vy : MatrixValue V F x y) : MatrixValue W (ι F) (ι x) (ι y) := by
  intro i mi
  obtain ⟨t,mt,rfl⟩ := h.naturals mi
  obtain ⟨S,mf⟩ := mat.1
  rw [h.app mf mt,h.app dx.1 mt,h.app (mat.2 _ mt) (dx.2 _ mt),h.app my mt,vy _ mt]

def PortableGraph (V : ZFCModel.{0}) (h : V.obj) :=
  ∀ (W : ZFCModel.{0}) (ι : V.obj → W.obj), BaseChange V W ι → StandardApp W →
    ∀ Y b c g μ, Data W W.omega Y b c g μ → ∃ f, Meas W.toSets Y b Y b f ∧
      ∀ z, V.Map z V.omega V.two → W.app f (ι z) = ι (V.app h z)

theorem portable_matrix (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bk : DigitBook V N d C) (dom : BitDomain V d V.omega J)
    (mat : StarMatrix V N F) (mr : V.Map r J V.omega) (inj : V.InjOn r J)
    (graph : MatrixGraph V N d C J F r h) : PortableGraph V h := by
  intro W ι bc st Y b c g μ sy
  have mr' : W.Map (ι r) (ι J) W.omega := bc.omega ▸ bc.map mr
  obtain ⟨f,mf,gr⟩ := matrix_graph st (bc.scale sc) (bc.book sc bk) (bc.domain bk.1 dom)
    (bc.star sc mat) mr' (bc.injOn mr inj) sy
  refine ⟨f,mf,?_⟩
  intro z mz
  obtain ⟨u,mu,cp⟩ := copy_map mr mz (fun _ m => m) (fun _ m => (mr.2 _ m).1)
  have ev := (copies_iff mr mz mu (fun _ m => m) (fun _ m => (mr.2 _ m).1)).mp cp
  obtain ⟨x,dx,xu⟩ := decode_digits std sc bk (fun _ m => m) dom mu
  obtain ⟨y,my,vy⟩ := output_exists mat dx
  rw [graph u x y z mu dx xu my vy mz fun _ m => (ev _ m).symm]
  refine gr _ _ _ _ (bc.bits mu) (bc.full_word sc dx) (bc.code bk dom dx mu xu)
    (bc.stream my) (bc.output mat dx my vy) (bc.stream mz) ?_
  intro i mi
  obtain ⟨t,mt,rfl⟩ := (bc.members _ _).mp mi
  rw [bc.app mr mt,bc.app mz (mr.2 _ mt).1,bc.app mu mt,ev _ mt]

end
end IU11121.Spectra.FreshRows
