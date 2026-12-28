import IU11121RowsStopRun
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
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

open IU16410.CohenRealization
variable {ι : V.obj → W.obj} {G₀ : Set V.obj}
variable {F₁ Z₁ w₁' J₁ : W.obj}

def RunPlan (V : ZFCModel.{0}) (J H f p T q w S : V.obj) :=
  ∃ n C, V.mem n V.omega ∧ V.sub C S ∧
    (∀ z, V.mem z C → SameBits V H z w) ∧
    (∀ s a, V.atPair q s a → ∃ z x, V.mem z C ∧ V.Map x J V.two ∧
      RowView V J (V.app f n) z x ∧ MatchesTape V p T s x) ∧
    ∀ i, V.mem i n → ∃ k, V.mem k V.omega ∧ ∀ z x, V.mem z C → V.Map x J V.two →
      RowView V J (V.app f i) z x → StopsBy V p T k x

theorem run_plan (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (mass : InternalTree.Positive V.toSets κ N p T r)
    (sq : V.Product V.omega V.omega J) (law : Data V L Z b c g μ)
    (ft : FreshTrials V J L f) (hl : V.sub H L)
    (apart : ∀ n i, V.mem n V.omega → V.mem i J → ¬ V.mem (V.app (V.app f n) i) H)
    (cl : ProductClosed V Z c S) (bd : SectionsBounded V L Z c μ H S)
    (mw : V.mem w S) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      RunPlan V J H f p T q w S := by
  obtain ⟨E,pos,_,fr⟩ := bd.positive std law cl mw
  obtain ⟨X,b',c',g',ν,Q⟩ := Data.for_bits V J
  obtain ⟨m,pm,sus⟩ := positive_mass tr.2.1 mass 1
  rw [one_mul] at sus
  obtain ⟨z,wz⟩ := low_set 1 m
  obtain ⟨A,ma,le,_,read⟩ := tape_law std sc tr sq Q pm wz sus
  have pa : IU11121.Positive V.toSets b' ν A :=
    ⟨ma,fun e => weight_pos ProductSpace.N.one_pos pm wz (empty_bound (by rwa [e] at le))⟩
  obtain ⟨n,C,mn,pc,cl,cs,good,bad⟩ := first_trial std law Q pos pa ft
  obtain ⟨u,ln⟩ := lens_of Q.alg.1 law.alg.1 (ft.1 _ mn).1 (ft.1 _ mn).2
  obtain ⟨D,pd,_,im⟩ := positive_lens_image std law Q ln (V.omega_square sq) cl pc
  have live (x) (mx : V.mem x D) : LiveTape V κ N p T x := by
    obtain ⟨m,w,mw,rfl⟩ := (im _).mp mx
    obtain ⟨y,my,v⟩ := good w mw
    have e := V.map_ext ((Q.alg.1 _).mp m) ((Q.alg.1 _).mp (Q.sub pa.1 _ my))
      (fun i mi => (ln.view _ (law.sub pc.1 _ mw) _ mi).trans (v _ mi))
    rw [e]
    exact ((read _).mp my).2
  obtain ⟨q,U,v,cq,ref,tq,hits⟩ := positive_thinning std sc tr nn sq Q pd live
  obtain ⟨Y,ry⟩ := V.cut S (push C (push L (push H (V.env w))))
    (fun z => ∃ y, V.mem y (z 1) ∧ Clamp V (z 2) (z 3) (z 4) y (z 0))
    (by apply ZFCModel.D.some; apply ZFCModel.D.both; apply ZFCModel.D.atom; apply clampD std)
  change ∀ z, V.mem z Y ↔ V.mem z S ∧ ∃ y, V.mem y C ∧ Clamp V L H w y z at ry
  have eq (i j y z) (mi : V.mem i V.omega) (mj : V.mem j J) (c : Clamp V L H w y z) :
      V.app z (V.app (V.app f i) j) = V.app y (V.app (V.app f i) j) :=
    (c _ ((ft.1 _ mi).1.2 _ mj).1).2 (apart _ _ mi mj)
  refine ⟨q,cq,ref,n,Y,mn,fun _ m => ((ry _).mp m).1,?_,?_,?_⟩
  · intro z mz i mi
    obtain ⟨_,_,_,c⟩ := (ry _).mp mz
    exact (c i (hl _ mi)).1 mi
  · intro s a e
    obtain ⟨_,mq⟩ := tq.1
    obtain ⟨x,mx,hit⟩ := hits _ (pair_domain mq e).1
    obtain ⟨m,y,my,rfl⟩ := (im _).mp mx
    obtain ⟨my',z,mz,c⟩ := (fr _).mp (cs _ my)
    exact ⟨z,_,(ry _).mpr ⟨mz,y,my,c⟩,(Q.alg.1 _).mp m,
      fun j mj => (eq _ _ _ _ mn mj c).trans (ln.view _ my' j mj).symm,hit⟩
  intro i mi
  have mi' := V.omega_ord.1 _ mn _ mi
  obtain ⟨t,lt⟩ := lens_of Q.alg.1 law.alg.1 (ft.1 _ mi').1 (ft.1 _ mi').2
  obtain ⟨R,_,cr,ir⟩ := positive_lens_image std law Q lt (V.omega_square sq) cl pc
  obtain ⟨k,mk,stop⟩ := stop_before std sc tr sq Q cr (by
    intro x mx l
    obtain ⟨m,y,my,rfl⟩ := (ir _).mp mx
    exact bad _ _ _ mi my ((read _).mpr ⟨m,l⟩) fun _ m => (lt.view _ (law.sub pc.1 _ my) _ m).symm)
  refine ⟨k,mk,?_⟩
  intro z x mz mx vx
  obtain ⟨_,y,my,c⟩ := (ry _).mp mz
  have my' := law.sub pc.1 _ my
  apply stop
  exact (ir _).mpr ⟨(Q.alg.1 _).mpr mx,y,my,V.map_ext
    ((Q.alg.1 _).mp (lt.mp.2 _ my').1) mx fun j mj =>
      (lt.view _ my' j mj).trans ((eq _ _ _ _ mi' mj c).symm.trans (vx _ mj))⟩

end
end IU11121.Spectra.FreshRows
