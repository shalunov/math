import IU4102PrivateMix
import IU4102FrozenCodes
import IU4102PrivatePatch
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}

theorem PhysicalChart.spliceAny (H : ZF V) (ha : ord a) (hl : ord l)
    (chart : PhysicalChart w a I z o N X p) (ax : A ∈ X) (bx : B ∈ X) :
    ∃ Y, Y ∈ X ∧ RawBelow A Y l ∧ RawAfter a B Y l := by
  rcases compareOrd H hl ha with la|al
  · exact chart.highSplice H ha la ax bx
  exact ⟨A,ax,fun _ _ _ => Iff.rfl,fun r ra rl => (rl (hl.1 a al _ ra)).elim⟩

theorem PhysicalChart.nearSelf
    (chart : PhysicalChart w a I z o N X p) (ax : A ∈ X) (d : V) :
    Near w I z o N d A A := by
  intro _ _ _ _ _ _ _ _ m n
  cases ((chart.space _).mp ax).cellUnique m n
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

set_option maxHeartbeats 1800000 in
theorem FrozenCodes.spread (H : ZF V) (ha : ord a)
    (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (spec : FrozenCodes w i c₀ l u v V₀ V₁ P) : Spread w u P := by
  have hj := succOrd (ordMember ha ia) ij
  have hl := succOrd hj jl
  have kj := hj.1 _ (succMem ij) _ (succMem ki)
  have st := full.unequal hl (hl.1 _ (succMem jl) _ kj) (hl.1 _ (succMem jl) _ (succMem ij))
    (succMem jl) hj kj (succMem ij) (mid.extra.unique (fun e => e.1 trivial))
  intro r s d rp rs dw
  obtain ⟨_,s₀,t,A,B,Y,Z,rs₀,rt,sa,sb,ty,tz,lock⟩ := (spec r).mp rp
  cases unique prod.fst rs₀ rs
  have yx := (typed full.graphs.1 ty).2
  have zx := (typed full.graphs.2 tz).2
  have rz := (chart.space _).mp zx
  refine ⟨d,dw,?_⟩
  intro x gx sx
  obtain ⟨A',xa⟩ := total full.graphs.1 gx
  obtain ⟨B',xb⟩ := total full.graphs.2 gx
  obtain ⟨ax,bx,pat⟩ := (full.exactRange _ _).mp ⟨x,xa,xb⟩
  obtain ⟨na,nb⟩ := full.keep _ _ _ _ _ _ _ sa sb xa xb dw sx
  obtain ⟨Y',yx',lo,hi⟩ := chart.spliceAny H ha hl ax yx
  have ny := chart.hybridNear H bank yx yx' lock.1 (fun _ _ _ _ => Iff.rfl) lo hi na
    (chart.nearSelf yx d)
  obtain ⟨M,mx,bm,zm⟩ := chart.highSplice H ha (succLt H ha ij ia)
    (typed full.graphs.2 sb).2 zx
  obtain ⟨M',mx',bm',zm'⟩ := chart.highSplice H ha (succLt H ha ij ia) bx zx
  have nm := chart.hybridNear H bank mx mx' bm zm bm' zm' nb (chart.nearSelf zx d)
  have orig : PrivateMix w a i c₀ M Z Z := by
    refine ⟨rz,?_,?_⟩
    · intro r ri f
      by_cases rj : r ∈ j
      · have rl := ((ij r).mp rj).resolve_right ri
        exact (bm _ rj f).symm.trans (lock.2.1 _ rl f)
      by_cases ra : r ∈ a
      · exact (zm _ ra rj f).symm
      exact iff_of_false (fun eq => ra (typed ((chart.space _).mp mx).family eq).1)
        (fun eq => ra (typed rz.family eq).1)
    intro m n mw _
    have eq : SameSplit i B M := bm _ (succMem ij)
    exact ⟨fun inc => (lock.2.2 _ _ mw inc).symm.trans (eq.links m n),fun _ => Iff.rfl⟩
  obtain ⟨Z',mix⟩ := privateMix H ki ((chart.space _).mp mx') rz c₀
  have nz := orig.near bank ki ((chart.space _).mp mx) rz ((chart.space _).mp mx') rz mix nm
    (chart.nearSelf zx d)
  obtain ⟨r',ra,rm⟩ := st.extend x _ _ _ _ xa xb yx' mx' lo bm'
  have seed := ((full.exactRange _ _).mp ⟨r',ra,rm⟩).2.2
  obtain ⟨t',gt,tt,ty',tz'⟩ := full.reopen _ _ _ _ _ _ ty tz yx'
    ((chart.space _).mpr mix.1) (mix.typedPair H ki ij mid seed) dw ny nz
  obtain ⟨q,qx,qt⟩ := prod.pair _ _ gx gt
  refine ⟨q,(spec _).mpr ⟨(typed prod.fst qx).1,x,t',A',B',Y',Z',qx,qt,xa,xb,ty',tz',
    lo,?_,?_⟩,qx,(prod.prefixEq _ _ _ _ _ _ _ rs₀ rt qx qt dw).mpr ⟨sx,tt⟩⟩
  · intro r ri f
    exact (bm' _ (hj.1 _ (succMem ij) _ ri) f).trans
      (mix.2.1 _ (fun eq => noSelfMem H _ (eq ▸ ri)) f)
  intro m t mw inc
  have eq : SameSplit i B' M' := bm' _ (succMem ij)
  exact (eq.links m t).trans ((mix.lockedRows H ki ((chart.space _).mp mx')).2.2 _ _ inc)

#print axioms FrozenCodes.spread
end IU4102.Native
