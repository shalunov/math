import IU11121RowsWired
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


def Drives (V : ZFCModel.{0}) (ω U h v X : V.obj) :=
  ∀ n, V.mem n ω → ∃ j a b, j = V.ordered v n ∧ V.atPair h j a ∧
    V.atPair U a b ∧ V.atPair X n b

def Clear (V : ZFCModel.{0}) (h w : V.obj) :=
  ∀ j a, V.atPair h j a → ∀ r n, V.mem r w → a ≠ V.ordered r n

def Clash (V : ZFCModel.{0}) (o v ω x l U s F L A u E h : V.obj) :=
  ∃ X Y z a b, V.mem X x ∧ V.mem Y x ∧ V.mem z x ∧
    Drives V ω U h o X ∧ Drives V ω U h v Y ∧
    V.atPair l X a ∧ V.mem a s ∧ V.atPair l z b ∧ V.atPair F a b ∧
    ∀ n, V.mem n ω → (V.atPair z n v ↔ ∀ i, V.mem i ω →
      ∃ m, V.mem m ω ∧ ∃ Z, V.mem Z L ∧ ∃ H, V.mem H L ∧
        Slot V A n i m Z H ∧ ∀ r, V.mem r ω → V.mem r Z → (V.mem r H ↔ Tap V o v U u E X Y r))

def Excludes (V : ZFCModel.{0}) (o v ω x l U s F L A u E H w : V.obj) :=
  ∀ h, V.mem h H → Clear V h w → ¬ Clash V o v ω x l U s F L A u E h

theorem dExcludes (V : ZFCModel.{0}) (o v ω x l U s F L A u E H w : Nat) :
    V.D (fun a => Excludes V (a o) (a v) (a ω) (a x) (a l) (a U) (a s) (a F)
      (a L) (a A) (a u) (a E) (a H) (a w)) := by
  unfold Excludes Clear Clash Drives Slot Tap
  sets16410

variable (R : RandomOver V W k) {U' : W.obj}

theorem carry_one : R.old V.one = W.one := by
  unfold Sets.one
  rw [lift_succ,lift_empty]

theorem carry_clear (mh : V.Map h j R.bits) :
    Clear W (R.old h) (R.old w) ↔ OffRows V j h w := by
  constructor
  · intro no z mz r n mr eq
    apply no _ _ ((lift_edge R _ _ _).mpr (mh.2 _ mz).2) _ (R.old n) ((lift_mem R _ _).mpr mr)
    rw [eq,lift_ordered]
  intro off z a hza r n mr eq
  have map := (lift_map R mh).1
  obtain ⟨z',mz',rfl⟩ := (R.membership _ _).mp (pair_domain map hza).1
  obtain ⟨r',mr',rfl⟩ := (R.membership _ _).mp mr
  obtain ⟨p,q,_,_,pq⟩ := (R.product.1 _).mp (mh.2 _ mz').1
  have val := ((lift_map R mh).2 _ mz').symm.trans ((map_at map hza).trans eq)
  rw [pq,lift_ordered] at val
  have ep := R.inj _ _ (ordered_inj (M := W) val).1
  exact off _ mz' _ q mr' (ep ▸ pq)

theorem axis_drive (arr : ArrayBit R U') (sq : ProdSet V.toSets V.two V.omega j)
    (mh : V.Map h j R.bits) (hv : V.mem v V.two) (mx : W.Map x₁ W.omega W.two) :
    Drives W W.omega U' (R.old h) (R.old v) x₁ ↔
      ∀ n, V.mem n V.omega → W.app x₁ (R.old n) =
        W.app U' (R.old (V.app h (V.ordered v n))) := by
  constructor
  · intro drv n mn
    obtain ⟨p,a,b,rfl,ha,hu,hx⟩ := drv _ ((lift_omega R) ▸ (lift_mem R _ _).mpr mn)
    rw [← lift_ordered R] at ha
    have e := ((lift_map R mh).2 _ ((prod_mem sq).mpr ⟨hv,mn⟩)).symm.trans
      (map_at (lift_map R mh).1 ha)
    rw [e,map_at mx hx,map_at arr.1 hu]
  intro val t mt
  obtain ⟨n,mn,rfl⟩ := (R.membership V.omega t).mp ((lift_omega R).symm ▸ mt)
  have jn := (prod_mem sq).mpr ⟨hv,mn⟩
  have mn' := (lift_mem R _ _).mpr (mh.2 _ jn).1
  exact ⟨_,_,_,lift_ordered R _ _,(lift_edge R _ _ _).mpr (mh.2 _ jn).2,(arr.1.2 _ mn').2,
    val n mn ▸ (mx.2 _ mt).2⟩

end
end IU11121.Spectra.FreshRows
