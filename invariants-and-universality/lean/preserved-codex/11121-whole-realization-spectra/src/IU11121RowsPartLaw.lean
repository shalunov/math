import IU11121RowsGraphModels
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def ContinuousFromBelow (V : ZFCModel.{0}) (d f : V.obj) :=
  ∀ g a, V.Map g V.omega d → Inc V.toSets g → UnionSeq V.toSets g a →
    ∀ q, V.mem q (V.app f a) → ∃ n, V.mem n V.omega ∧ V.mem q (V.app f (V.app g n))

def PartLaw (V : ZFCModel.{0}) (i d e ρ F f : V.obj) :=
  ChargeE V d f ∧ ContinuousFromBelow V d f ∧ BelowE V e f ρ ∧
    ∀ a, V.mem a d → ¬ Hit V.toSets i F a → qty V f a = 0

def RawLimit (V : ZFCModel.{0}) (ω d f : V.obj) :=
  ∀ g a, V.Map g ω d →
    (∀ n k x y, V.mem n ω → k = V.succ n → V.atPair g n x → V.atPair g k y → V.sub x y) →
    (∀ z, V.mem z a ↔ ∃ n t, V.mem n ω ∧ V.atPair g n t ∧ V.mem z t) →
    ∀ q t, V.atPair f a t → V.mem q t →
      ∃ n u v, V.mem n ω ∧ V.atPair g n u ∧ V.atPair f u v ∧ V.mem q v

theorem limit_iff (sd : Sigma V.toSets p d) (cf : ChargeE V d f) :
    RawLimit V V.omega d f ↔ ContinuousFromBelow V d f := by
  unfold RawLimit ContinuousFromBelow
  refine forall_congr' fun g => forall_congr' fun a =>
    imp_congr_right fun mg => imp_congr ?_ ?_
  · constructor
    · exact fun h n mn => h n _ _ _ mn rfl (mg.2 _ mn).2 (mg.2 _ (V.laws.infinity.1.2 _ mn)).2
    rintro inc n _ x y mn rfl nx ky
    rw [← map_at mg nx,← map_at mg ky]
    exact inc _ mn
  have eq : (∀ z, V.mem z a ↔ ∃ n t, V.mem n V.omega ∧ V.atPair g n t ∧ V.mem z t) ↔
      UnionSeq V.toSets g a := by
    refine forall_congr' fun z => iff_congr Iff.rfl ?_
    exact ⟨fun ⟨n,_,m,h,z⟩ => ⟨n,m,(map_at mg h).symm ▸ z⟩,
      fun ⟨n,m,z⟩ => ⟨n,_,m,(mg.2 _ m).2,z⟩⟩
  rw [eq]
  refine imp_congr_right fun un => forall_congr' fun q => ?_
  have ma := sd.2.2.2 _ _ mg un
  constructor
  · intro h m
    obtain ⟨n,u,v,mn,nu,uv,mv⟩ := h _ (cf.1.2 _ ma).2 m
    exact ⟨n,mn,by rw [map_at mg nu,map_at cf.1 uv];exact mv⟩
  intro h t at' m
  rw [← map_at cf.1 at'] at m
  obtain ⟨n,mn,mv⟩ := h m
  exact ⟨n,_,_,mn,(mg.2 _ mn).2,(cf.1.2 _ (mg.2 _ mn).1).2,mv⟩

def RawLaw (V : ZFCModel.{0}) (ω o C i d e ρ F f : V.obj) :=
  RawBounded V C d o f ∧ RawLimit V ω d f ∧
  (∀ u v w, V.mem u e → V.atPair f u v → V.atPair ρ u w → V.sub v w) ∧
  ∀ a t, V.atPair f a t → t ≠ o → ∃ x y, V.mem x i ∧ V.atPair F x y ∧ V.atPair a x y

theorem dRawLaw (V : ZFCModel.{0}) (ω o C i d e ρ F f : Nat) :
    V.D (fun s => RawLaw V (s ω) (s o) (s C) (s i) (s d) (s e) (s ρ) (s F) (s f)) := by
  unfold RawLaw
  apply D.both (dRawBounded V C d o f)
  unfold RawLimit
  sets16410

theorem part_iff_raw (sd : Sigma V.toSets p d) (ed : V.sub e d) (cρ : ChargeE V d ρ)
    (mf : V.Map F i i) :
    RawLaw V V.omega V.empty (money V) i d e ρ F f ↔ PartLaw V i d e ρ F f := by
  have al := sigma_field sd
  constructor
  · rintro ⟨⟨m,_,add⟩,ct,l,r⟩
    have cf : ChargeE V d f := by
      refine ⟨m,?_⟩
      intro a u t ma mu dis un
      exact (amount_read _ _ _).mp (add a u t _ _ _ (qty_at m ma) (qty_at m mu)
        (qty_at m (sigma_cup sd ma mu un)) dis un)
    refine ⟨cf,(limit_iff sd cf).mp ct,fun _ m' => l _ _ _ m'
      (qty_at m (ed _ m')) (qty_at cρ.1 (ed _ m')),?_⟩
    intro a ma miss
    apply (qty_zero m ma).mpr
    by_contra ne
    obtain ⟨x,y,mx,xy,ay⟩ := r _ _ (m.2 _ ma).2 ne
    exact miss ⟨_,mx,by rw [map_at mf xy];exact ay⟩
  rintro ⟨cf,ct,l,r⟩
  refine ⟨⟨cf.1,fun _ _ _ _ m => (V.laws.empty_spec _ m).elim,?_⟩,
    (limit_iff sd cf).mpr ct,?_,?_⟩
  · exact ((bounded_iff al (fun _ m => m) cf).mpr ⟨cf,fun _ _ => le_rfl⟩).2.2
  · intro a u v ma fu rv
    rw [← map_at cf.1 fu,← map_at cρ.1 rv,
      ← qty_val cf.1 (ed _ ma),← qty_val cρ.1 (ed _ ma)]
    exact l _ ma
  intro a t p' ne
  have ma := (pair_domain cf.1 p').1
  have hit : Hit V.toSets i F a := by
    by_contra n
    exact ne ((map_at cf.1 p').symm.trans ((qty_zero cf.1 ma).mp (r _ ma n)))
  obtain ⟨x,mx,h⟩ := hit
  exact ⟨_,_,mx,(mf.2 _ mx).2,h⟩

end
end IU11121.Spectra.FreshRows
