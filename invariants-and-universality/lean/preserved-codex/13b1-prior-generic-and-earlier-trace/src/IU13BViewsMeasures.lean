import IU13BOverlapActual

namespace IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


def Length (M : ZFCModel.{0}) (z n : M.obj) := ∃ h, z = M.ordered n h

def Mass (M : ZFCModel.{0}) (μ z n E : M.obj) :=
  ∃ X, M.mem X μ ∧ ∀ s, Rising M s n X → M.atPair E z s

structure Bundle (M : ZFCModel.{0}) (κ μ T P D η : M.obj) : Prop where
  boards : ∀ z, M.mem z T ↔ Shape M M.omega z False
  labels : M.Product M.omega κ P
  states : M.Product T (M.power P) D
  rows : M.Rel T (M.power D) η (fun z E => ∃ n, Length M z n ∧ Mass M μ z n E)

theorem bundle (M : ZFCModel.{0}) (κ μ : M.obj) : ∃ T P D η, Bundle M κ μ T P D η := by
  obtain ⟨T,a,b⟩ := Safety.boards M False
  obtain ⟨P,p₁⟩ := M.cartesian M.omega κ
  obtain ⟨D,d'⟩ := M.cartesian T (M.power P)
  obtain ⟨η,j⟩ := M.relate T (M.power D) (M.env μ)
    (fun s => ∃ n, Length M (s 0) n ∧ Mass M (s 2) (s 0) n (s 1))
    (by unfold Length Mass Rising; sets16410)
  exact ⟨_,_,_,_,fun _ => ⟨shape_iff.mp a _,b _⟩,p₁,d',j⟩

theorem Length.unique (h' : Length M z n) (b' : Length M z m) : n = m := by
  obtain ⟨_,rfl⟩ := h'
  obtain ⟨_,j⟩ := b'
  exact (ordered_inj (M := M) j).1

theorem length_of (h' : Shape M M.omega z False) : ∃ n, M.mem n M.omega ∧ Length M z n := by
  obtain ⟨i,_,_,_,_,_,k,_,_,_,_,_,_,_,_,_,_,_,h⟩ := h'
  exact ⟨i,k,_,h⟩

theorem Bundle.row (h' : Bundle M κ μ T P D η) (hz : M.mem z T) (b' : Length M z n)
    (m : M.sub E D) : M.atPair η z E ↔ Mass M μ z n E := by
  rw [h'.rows.2 _ _ hz ((M.laws.power_spec _ _).mpr m)]
  exact ⟨fun ⟨_,i₀,u₀⟩ => i₀.unique b' ▸ u₀,fun a => ⟨_,b',a⟩⟩

theorem Bundle.inside (h' : Bundle M κ μ T P D η) (hz : M.mem z T) (b' : M.mem n M.omega)
    (p' : M.Map f n κ) : M.atPair D z f :=
  (h'.states _).mpr ⟨_,_,hz,graph_member h'.labels (M.omega_ord.1 _ b') p',rfl⟩

theorem slice (a' : Rising M g m X) (b' : M.sub n m) :
    ∃ s, Rising M s n X ∧ M.sub s g := by
  obtain ⟨s,j,t⟩ := Wadge.restrict_map a'.1 b'
  exact ⟨s,⟨j,fun _ _ _ _ ha hb => a'.2 _ _ _ _ (t _ ha) (t _ hb)⟩,t⟩

theorem shorter (o : M.Ordinal κ) (w : M.mem M.omega κ) (hn : M.mem n M.omega) :
    M.sub n κ := o.1 _ (o.1 _ w _ hn)

theorem constant (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (hn : M.mem n M.omega) (z E : M.obj) :
    ∃ X, M.mem X μ ∧ ∀ s t, Rising M s n X → Rising M t n X →
      (M.atPair E z s ↔ M.atPair E z t) := by
  obtain ⟨Y,d₀⟩ := M.map_space n κ
  obtain ⟨R,h⟩ := M.cut Y (push E (M.env z)) (fun e => M.atPair (e 1) (e 2) (e 0))
    (by int16410)
  obtain ⟨X,m',b'⟩ := ramsey o u₀ l w n hn R
  have e (s) (i' : Rising M s n X) : M.mem s R ↔ M.atPair E z s :=
    (h _).trans (and_iff_right ((d₀ _).mpr (i'.weaken (u₀.sets _ m')).1))
  exact ⟨X,m',fun s t v' k' => (e _ v').symm.trans ((b' s t v' k').trans (e _ k'))⟩

theorem Bundle.decisions (h' : Bundle M κ μ T P D η) (o : M.Ordinal κ)
    (u₀ : Ultra M κ μ) (l : Normal M κ μ) (w : M.mem M.omega κ) : Decides M D η := by
  intro z hz f g b' c'
  obtain ⟨n,hn,w₀⟩ := length_of hz
  have a' := (h'.boards _).mpr hz
  obtain ⟨X,m',k'⟩ := constant o u₀ l w hn z f
  obtain ⟨a,r'⟩ := long o u₀ m'
  obtain ⟨s,t',_⟩ := slice r' (shorter o w hn)
  rw [h'.row a' w₀ b',h'.row a' w₀ (show M.sub g D from fun _ k => ((c' _).mp k).1)]
  by_cases i' : M.atPair f z s
  · exact .inl ⟨_,m',fun _ v' => (k' _ _ t' v').mp i'⟩
  exact .inr ⟨_,m',fun _ v' => (c' _).mpr
    ⟨h'.inside a' hn (v'.weaken (u₀.sets _ m')).1,mt (k' _ _ t' v').mpr i'⟩⟩


theorem census (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (hn : M.mem n M.omega)
    (frequent : ∀ X, M.mem X μ → ∃ s, Rising M s n X ∧ M.atPair E z s) :
    Mass M μ z n E := by
  obtain ⟨X,j,c⟩ := constant o u₀ l w hn z E
  obtain ⟨s,b',y'⟩ := frequent X j
  exact ⟨X,j,fun _ k' => (c _ _ b' k').mp y'⟩

theorem project (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (hn : M.mem n M.omega) (hm : M.mem m M.omega)
    (p' : Rising M p n m)
    (test : ∀ s t, Rising M s n κ → Rising M t m κ → Change M t p s →
      (M.atPair E z s ↔ M.atPair R z₀ t)) :
    Mass M μ z n E ↔ Mass M μ z₀ m R := by
  constructor
  · rintro ⟨X,k',h⟩
    refine ⟨_,k',?_⟩
    intro t y'
    obtain ⟨s,j,e'⟩ := compose_rising p' y'
    exact (test _ _ (j.weaken (u₀.sets _ k')) (y'.weaken (u₀.sets _ k')) e').mp (h _ j)
  rintro ⟨Y,hY,h⟩
  apply census o u₀ l w hn
  intro X hX
  obtain ⟨Z,c,sub,sub'⟩ := u₀.inter _ _ hX hY
  obtain ⟨a,v'⟩ := long o u₀ c
  obtain ⟨t,y',_⟩ := slice v' (shorter o w hm)
  obtain ⟨s,j,e'⟩ := compose_rising p' y'
  exact ⟨s,j.weaken sub,(test _ _ (j.weaken (u₀.sets _ c))
    (y'.weaken (u₀.sets _ c)) e').mpr (h _ (y'.weaken sub'))⟩

end IU13B1.Views
