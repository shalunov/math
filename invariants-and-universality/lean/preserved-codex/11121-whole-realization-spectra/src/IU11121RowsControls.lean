import IU11121RowsNaming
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


def Triple (V : ZFCModel.{0}) (a b c : V.obj) := V.ordered a (V.ordered b c)

def Triples (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ z, V.mem z X ↔ ∃ a b c, V.mem a V.omega ∧ V.mem b V.omega ∧ V.mem c V.omega ∧
    z = Triple V a b c

theorem triples (V : ZFCModel.{0}) : ∃ X, Triples V X ∧ V.AtMost X V.omega := by
  obtain ⟨Q,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨X,pr⟩ := V.cartesian V.omega Q
  have sm := V.omega_square sq
  refine ⟨X,?_,ZFCModel.trans (M := V) (product_bound pr sq (V.refl_bound _) sm) sm⟩
  intro z
  rw [pr]
  constructor
  · rintro ⟨i,y,mi,my,rfl⟩
    obtain ⟨u,v,mu,mv,rfl⟩ := (sq _).mp my
    exact ⟨_,_,_,mi,mu,mv,rfl⟩
  rintro ⟨i,u,v,mi,mu,mv,rfl⟩
  exact ⟨_,_,mi,(sq _).mpr ⟨_,_,mu,mv,rfl⟩,rfl⟩

theorem triple_inj (eq : Triple V a b c = Triple V d e f) : a = d ∧ b = e ∧ c = f :=
  ⟨(ordered_inj (M := V) eq).1,ordered_inj (M := V) (ordered_inj (M := V) eq).2⟩

theorem tower_controls (P : Data V j x b c f g) (tt : Tower V c t) :
    ∃ s, V.sub s j ∧ V.AtMost s V.omega ∧
      ∀ n i m, V.mem n V.omega → V.mem i V.omega → V.mem m V.omega →
        ∃ u, FiniteSubset V.toSets u s ∧ Controls V x (V.app (V.app (V.app t n) i) m) u := by
  obtain ⟨X,xt,sm⟩ := triples V
  have z := V.laws.infinity.1.1
  obtain ⟨l,ml,ol⟩ := onto_of_small sm ⟨_,(xt _).mpr ⟨_,_,_,z,z,z,rfl⟩⟩
  obtain ⟨r,hr⟩ := V.relate V.omega (V.power j) (push l (push t (push V.omega (V.env x))))
    (fun a => ∃ n i m v w e, (∃ p q, V.atPair (a 2) (a 0) p ∧ p = V.ordered n q ∧ q = V.ordered i m) ∧
      V.atPair (a 3) n v ∧ V.atPair v i w ∧ V.atPair w m e ∧
      (∃ k, V.mem k (a 4) ∧ V.Equinum (a 1) k) ∧ Controls V (a 5) e (a 1)) (by
        unfold Controls
        sets16410)
  obtain ⟨_,mt⟩ := tt.1
  obtain ⟨F,mF,ev⟩ := select hr (by
    intro a ma
    obtain ⟨n,i,m,mn,mi,mm,eq⟩ := (xt _).mp (ml.2 _ ma).1
    obtain ⟨_,mv⟩ := (tt.2 _ mn).1
    have mw := (tt.2 _ mn).2 _ mi
    obtain ⟨_,u,fu,ctrl⟩ := (P.led.1 _).mp (mw.2 _ mm).1
    exact ⟨u,(V.laws.power_spec _ _).mpr fu.1,n,i,m,_,_,_,⟨_,_,(ml.2 _ ma).2,eq,rfl⟩,
      (mt.2 _ mn).2,(mv.2 _ mi).2,(mw.2 _ mm).2,fu.2,ctrl⟩)
  obtain ⟨s,sj,ss,sub⟩ := union_bound (V := V) ⟨V.omega_card,.inl rfl⟩ (fun _ m => m) mF (by
    intro a ma
    obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨k,mk,eq⟩,_⟩ := ev a ma
    exact ZFCModel.trans (M := V) (small_of_equinum eq) (sub_bound (V.omega_ord.1 _ mk)))
  refine ⟨s,sj,ss,?_⟩
  intro n i m mn mi mm
  obtain ⟨a,ma,eq⟩ := ol _ ((xt _).mpr ⟨_,_,_,mn,mi,mm,rfl⟩)
  obtain ⟨n',i',m',v,w,e,el,en,ei,em,fs,ctrl⟩ := ev a ma
  obtain ⟨p,q,mp,ep,rfl⟩ := el
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj (V := V) (eq.symm.trans ((map_at ml mp).trans ep))
  obtain ⟨_,mv⟩ := (tt.2 _ mn).1
  change V.atPair t n v at en
  rw [← map_at mt en] at ei
  rw [← map_at mv ei] at em
  rw [map_at ((tt.2 _ mn).2 _ mi) em]
  exact ⟨_,⟨sub a ma,fs⟩,ctrl⟩

end
end IU11121.Spectra.FreshRows
