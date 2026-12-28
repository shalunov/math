import IU11121RowsFullContinuum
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


def Early (V : ZFCModel.{0}) (m a b : V.obj) :=
  ∃ u v, V.atPair m a u ∧ V.atPair m b v ∧ V.mem u v

theorem early_iff (mm : V.Map m A k) (ha : V.mem a A) (hb : V.mem b A) :
    Early V m a b ↔ V.mem (V.app m a) (V.app m b) := by
  constructor
  · rintro ⟨u,v,au,bv,h⟩
    rw [map_at mm au,map_at mm bv]
    exact h
  exact fun h => ⟨_,_,(mm.2 _ ha).2,(mm.2 _ hb).2,h⟩

def FreshChoice (V : ZFCModel.{0}) (A m L r a x : V.obj) :=
  V.atPair L a x ∧ ∀ b, V.mem b A → Early V m b a →
    ∃ y, V.atPair r b y ∧ x ≠ y

theorem grow_choice (A i m L : V.obj) :
    ∃ r, (∀ a x y, V.atPair r a x → V.atPair r a y → x = y) ∧
      (∀ a x, V.atPair r a x → V.mem x i ∧ FreshChoice V A m L r a x) ∧
      ∀ a x, V.mem a A → V.mem x i → FreshChoice V A m L r a x → ∃ y, V.atPair r a y := by
  obtain ⟨M,box⟩ := V.cartesian A i
  obtain ⟨P,hP⟩ := V.relate M (V.power M) (push A (push m (V.env L)))
    (fun z => ∃ a x, z 0 = V.ordered a x ∧ FreshChoice V (z 2) (z 3) (z 4) (z 1) a x)
    (by unfold FreshChoice Early;sets16410)
  obtain ⟨r,br,mx⟩ := saturate V M P
  refine ⟨r,br.2.1,?_,?_⟩
  · intro a x ax
    obtain ⟨t,sub,e⟩ := br.row ax
    obtain ⟨w,_,b,y,eq,l,good⟩ := (rel_all hP _ _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    refine ⟨((prod_mem box).mp w).2,l,fun b mb ba => ?_⟩
    obtain ⟨v,bv,ne⟩ := good _ mb ba
    exact ⟨_,sub _ bv,ne⟩
  · intro a x ma mi ready
    have w := (prod_mem box).mpr ⟨ma,mi⟩
    exact mx _ _ w ⟨r,fun _ h => h,(rel_all hP _ _).mpr
      ⟨w,(V.laws.power_spec _ _).mpr br.1,a,x,rfl,ready⟩⟩

theorem unused_choice (card : V.Card k) (mm : V.Map m A k) (inj : V.InjOn m A)
    (ma : V.mem a A) (big : V.AtMost k S)
    (funct : ∀ b x y, V.atPair r b x → V.atPair r b y → x = y) :
    ∃ x, V.mem x S ∧ ∀ b, V.mem b A → Early V m b a → ¬ V.atPair r b x := by
  by_contra no
  apply smaller card (mm.2 _ ma).1
  apply ZFCModel.trans big
  obtain ⟨T,hT⟩ := V.relate S (V.app m a) (push A (push m (V.env r)))
    (fun z => ∃ b, V.mem b (z 2) ∧ V.atPair (z 3) b (z 1) ∧ V.atPair (z 4) b (z 0))
    (by sets16410)
  apply disjoint_codes hT
  · intro x mx
    by_contra miss
    apply no
    refine ⟨x,mx,fun b mb ba bx => ?_⟩
    exact miss ⟨_,(early_iff mm mb ma).mp ba,b,mb,(mm.2 _ mb).2,bx⟩
  · rintro x y u _ _ _ ⟨b,mb,bu,bx⟩ ⟨c,mc,cu,cy⟩
    have eq := inj _ _ mb mc ((map_at mm bu).trans (map_at mm cu).symm)
    subst c
    exact funct _ _ _ bx cy

end
end IU11121.Spectra.FreshRows
