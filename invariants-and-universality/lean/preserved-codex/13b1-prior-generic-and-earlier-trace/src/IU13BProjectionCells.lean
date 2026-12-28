import IU13BProjectionLong

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}


theorem Rising.weaken (a : Rising M s n X) (t : M.sub X Y) : Rising M s n Y :=
  ⟨widen a.1 t,a.2⟩

theorem Solid.weaken (a : Solid M n R Y) (t : M.sub X Y) : Solid M n R X :=
  fun _ _ p q => a _ _ (p.weaken t) (q.weaken t)

theorem concert (d : M.Ordinal κ) (u : Ultra M κ μ) (o : Normal M κ μ)
    (w : M.mem M.omega κ) (b : M.mem β κ) (l : M.Map f β T) (m : M.Map g β M.omega) :
    ∃ X, M.mem X μ ∧ ∀ i, M.mem i β → Solid M (M.app g i) (M.app f i) X := by
  obtain ⟨_,r⟩ := M.relate β μ (push f (M.env g))
    (fun s => ∃ R n, M.atPair (s 2) (s 0) R ∧ M.atPair (s 3) (s 0) n ∧ Solid M n R (s 1))
    (by unfold Solid Rising; sets16410)
  change M.Rel _ _ _ (fun i X => ∃ R n, M.atPair f i R ∧ M.atPair g i n ∧ Solid M n R X) at r
  obtain ⟨a,j,t⟩ := select r (by
    intro i hi
    obtain ⟨X,v,e⟩ := ramsey d u o w _ (m.2 _ hi).1 (M.app f i)
    exact ⟨X,v,_,_,(l.2 _ hi).2,(m.2 _ hi).2,e⟩)
  obtain ⟨X,x,q⟩ := u.complete _ _ b j
  refine ⟨X,x,?_⟩
  intro i hi
  obtain ⟨_,_,y,z,p⟩ := t i hi
  rw [map_at l y,map_at m z]
  exact p.weaken (q i hi)

def LiftOf (M : ZFCModel.{0}) (F a f g : M.obj) :=
  ∀ i, M.mem i F → M.app g i = M.app a (M.app f i)

theorem rescale (a₀ : Rising M a κ X) (x₀ : M.sub X κ) (w : Falling M F d x κ f) :
    ∃ g, Falling M F d x κ g ∧ M.Map g F X ∧ LiftOf M F a f g := by
  obtain ⟨_,r⟩ := M.relate F X (push f (M.env a))
    (fun t => ∃ y, M.atPair (t 2) (t 0) y ∧ M.atPair (t 3) y (t 1)) (by int16410)
  change M.Rel _ _ _ (fun i z => ∃ y, M.atPair f i y ∧ M.atPair a y z) at r
  obtain ⟨g,m,v⟩ := select r (by
    intro i h
    obtain ⟨j,y⟩ := w.1.2 _ h
    obtain ⟨l,b⟩ := a₀.1.2 _ j
    exact ⟨_,l,_,y,b⟩)
  have y (i) (h : M.mem i F) : M.atPair a (M.app f i) (M.app g i) := by
    obtain ⟨_,k,l⟩ := v _ h
    rwa [map_at w.1 k]
  exact ⟨g,⟨widen m x₀,fun _ _ u v l t c => a₀.2 _ _ _ _ (y _ v) (y _ u)
    (w.2 _ _ u v l t c)⟩,m,fun _ b => (map_at a₀.1 (y _ b)).symm⟩

end IU13B1.Projection
