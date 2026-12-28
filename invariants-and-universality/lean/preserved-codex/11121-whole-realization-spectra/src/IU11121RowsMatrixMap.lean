import IU11121RowsOrbitNull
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

theorem output_exists (mat : StarMatrix V N F) (dx : DigitWord V N V.omega x) :
    ∃ y, V.Map y V.omega V.two ∧ MatrixValue V F x y := by
  obtain ⟨r,rd⟩ := V.relate V.omega V.two (push F (V.env x))
    (fun z => ∃ v w, V.atPair (z 2) (z 0) v ∧ V.atPair (z 3) (z 0) w ∧ V.atPair v w (z 1))
    (by sets16410)
  obtain ⟨_,mf⟩ := mat.1
  obtain ⟨y,my,ev⟩ := select rd (by
    intro i mi
    obtain ⟨m,e⟩ := (mat.2 _ mi).2 _ (dx.2 _ mi)
    exact ⟨_,m,_,_,(mf.2 _ mi).2,(dx.1.2 _ mi).2,e⟩)
  refine ⟨y,my,?_⟩
  intro i mi
  obtain ⟨v,w,l,k,t⟩ := ev _ mi
  change V.atPair F i v at l
  change V.atPair x i w at k
  rw [← map_at mf l,← map_at dx.1 k] at t
  exact map_at (mat.2 _ mi) t

theorem matrix_slot (bk : DigitBook V N d C)
    (xf : CodesDigits V d C V.omega x f) (xr : CodesDigits V d C V.omega v r)
    (uy : MatrixValue V F x y) (vw : MatrixValue V F v w)
    (mi : V.mem i V.omega)
    (eq : ∀ j, V.mem j (V.app d i) → V.app f (V.ordered i j) = V.app r (V.ordered i j)) :
    V.app y i = V.app w i := by
  obtain ⟨a,ma,ea,ra⟩ := xf _ mi
  obtain ⟨b,mb,eb,rb⟩ := xr _ mi
  have h := V.map_ext ma mb (fun j mj => (ra _ mj).symm.trans ((eq _ mj).trans (rb _ mj)))
  subst b
  obtain ⟨_,_,mc,_⟩ := bk.2.2 _ mi
  rw [← uy _ mi,← vw _ mi,← map_at mc ea,← map_at mc eb]

theorem finite_omega_bound (fs : FiniteSubset V.toSets S V.omega) :
    ∃ a : Iℕ V, V.sub S a.val := by
  obtain ⟨r,rd⟩ := V.relate S V.omega (V.env S) (fun z => z 0 = z 1) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select rd (fun _ m => ⟨_,fs.1 _ m,rfl⟩)
  obtain ⟨a,bd⟩ := numeric_image_bound fs.2 mf
  exact ⟨a,fun i m => (show i = V.app f i from ev _ m).symm ▸ bd _ m⟩

theorem matrix_map (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bk : DigitBook V N d C) (dom : BitDomain V d V.omega J)
    (law : Data V J X b c g μ) (out : Algebra V V.omega Y B) (mat : StarMatrix V N F) :
    ∃ p, Meas V.toSets X b Y B p ∧ ∀ u x y, V.mem u X → V.mem y Y →
      CodesDigits V d C V.omega x u → MatrixValue V F x y → V.app p u = y := by
  obtain ⟨r,rd⟩ := V.relate X Y (push d (push C (push F (V.env V.omega))))
    (fun z => ∃ x, CodesDigits V (z 2) (z 3) (z 5) x (z 0) ∧
      ∀ i, V.mem i (z 5) → V.app (V.app (z 4) i) (V.app x i) = V.app (z 1) i)
    (by unfold CodesDigits; solveTree11121 std)
  obtain ⟨p,mp,ev⟩ := select rd (by
    intro u mu
    obtain ⟨x,dx,xf⟩ := decode_digits std sc bk (fun _ m => m) dom ((law.alg.1 _).mp mu)
    obtain ⟨y,my,vy⟩ := output_exists mat dx
    exact ⟨y,(out.1 _).mpr my,x,xf,vy⟩)
  have read (u) (mu : V.mem u X) : ∃ x, CodesDigits V d C V.omega x u ∧
      MatrixValue V F x (V.app p u) := ev _ mu
  refine ⟨p,basic_meas out law.alg.2.1 mp ?_,?_⟩
  · rintro A ⟨s,v,fs,_,cy⟩
    obtain ⟨a,sa⟩ := finite_omega_bound fs
    obtain ⟨K,dk⟩ := bit_domain std bk.1 (V.omega_ord.1 _ a.num)
    have sub : V.sub K J := by
      intro z mz
      obtain ⟨i,j,mi,mj,e⟩ := (dk _).mp mz
      exact (dom _).mpr ⟨i,j,V.omega_ord.1 _ a.num _ mi,mj,e⟩
    obtain ⟨T,pre⟩ := project_event mp A
    refine ⟨T,law.field ((law.led.1 _).mpr ⟨fun _ m => ((pre _).mp m).1,K,
      ⟨sub,finite_bits bk a.num dk⟩,?_⟩),pre⟩
    intro u w mu mw eq
    obtain ⟨x,xf,uy⟩ := read _ mu
    obtain ⟨y,yg,vw⟩ := read _ mw
    have em (i) (mi : V.mem i s) : V.app (V.app p u) i = V.app (V.app p w) i := by
      apply matrix_slot bk xf yg uy vw (fs.1 _ mi)
      intro j mj
      have m := (dk _).mpr ⟨i,j,sa _ mi,mj,rfl⟩
      exact (map_at ((law.alg.1 _).mp mw)
        ((eq _ _ m).mp ((((law.alg.1 _).mp mu).2 _ (sub _ m)).2))).symm
    rw [pre,pre,cy,cy,and_iff_right mu,and_iff_right mw,
      and_iff_right (mp.2 _ mu).1,and_iff_right (mp.2 _ mw).1]
    exact ⟨fun k _ m => (em _ m).symm.trans (k _ m),fun k _ m => (em _ m).trans (k _ m)⟩
  intro u x y mu my xu vy
  obtain ⟨z,zu,vz⟩ := read _ mu
  exact V.map_ext ((out.1 _).mp (mp.2 _ mu).1) ((out.1 _).mp my)
    (fun _ mi => matrix_slot bk zu xu vz vy mi fun _ _ => rfl)

end
end IU11121.Spectra.FreshRows
