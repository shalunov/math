import IU11121RowsRegular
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


def OldInjections (V : ZFCModel.{0}) (j k H : V.obj) :=
  ∀ h, V.mem h H ↔ V.Map h j k ∧ V.InjOn h j

theorem injections (V : ZFCModel.{0}) (j k : V.obj) : ∃ H, OldInjections V j k H := by
  obtain ⟨G,hG⟩ := V.map_space j k
  obtain ⟨H,hH⟩ := V.cut G (V.env j) (fun s => ∀ n m y, V.mem n (s 1) → V.mem m (s 1) →
    V.atPair (s 0) n y → V.atPair (s 0) m y → n = m) (by sets16410)
  refine ⟨H,?_⟩
  intro h
  rw [hH,hG]
  apply and_congr_right
  intro mh
  exact ⟨fun inj n m mn mm eq => inj n m _ mn mm (mh.2 _ mn).2 (eq.symm ▸ (mh.2 _ mm).2),
    fun inj n m _ mn mm a b => inj n m mn mm ((map_at mh a).trans (map_at mh b).symm)⟩

def Routing (V : ZFCModel.{0}) (j u E : V.obj) :=
  ∀ n, V.mem n V.omega → V.mem n E → V.mem (V.app u n) j

variable {a₁ i₁ b₁ μ₁ p₁ d₁ ρ₁ U' s₁ F₁ c₁ f₁ g₁ l₁ b₀ : W.obj} {c₀ f₀ : V.obj}
variable (R : RandomOver V W k) (P₀ : Data V R.bits R.space R.events c₀ f₀ R.ν)

theorem carry_routing (sq : ProdSet V.toSets V.two V.omega j)
    (mu : V.Map u V.omega R.bits) (ok : Routing V j u E) :
    ∀ n, W.mem n W.omega → W.mem n (R.old E) → ∃ v t,
      W.mem v W.two ∧ W.mem t W.omega ∧ W.app (R.old u) n = W.ordered v t := by
  intro n mn me
  obtain ⟨m,mm,rfl⟩ := (R.membership V.omega _).mp ((lift_omega R).symm ▸ mn)
  obtain ⟨v,t,mv,mt,eq⟩ := (sq _).mp (ok _ mm ((lift_mem R _ _).mp me))
  refine ⟨R.old v,R.old t,(lift_two R) ▸ (lift_mem R _ _).mpr mv,
    (lift_omega R) ▸ (lift_mem R _ _).mpr mt,?_⟩
  rw [(lift_map R mu).2 _ mm,eq,lift_ordered]

include P₀

theorem driven (arr : ArrayBit R U') (sq : ProdSet V.toSets V.two V.omega j)
    (mh : V.Map h j R.bits) (ih : V.InjOn h j) (hv : V.mem v V.two)
    (mx : W.Map x₁ W.omega W.two) (drv : Drives W W.omega U' (R.old h) (R.old v) x₁) :
    AxisStream R U' h v x₁ := by
  obtain ⟨t,st⟩ := make_stream R P₀ arr sq mh ih hv
  have ev := (axis_drive R arr sq mh hv mx).mp drv
  have eq := W.map_ext mx st.1.1 (by
    intro i mi
    obtain ⟨n,mn,rfl⟩ := (R.membership V.omega _).mp ((lift_omega R).symm ▸ mi)
    exact (ev _ mn).trans (st.2 _ mn).symm)
  exact eq.symm ▸ st

theorem preclude (P : Data V j x b c f g)
    (ps : PlaneSample V j x b g i B μ t D z ρ) (law : Law V i B μ t D ρ)
    (arr : ArrayBit R U') (refl : Reflections R) (cw : V.InfiniteCard w) (nw : V.Next w k)
    (lawW : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁) (Q : Data W W.omega x₁ b₀ c₁ f₁ g₁)
    (rank : Ranks W x₁ b₀ g₁ l₁) (unit : OpenUnit W (W.app g₁ x₁) i₁)
    (mf : W.Map F₁ i₁ i₁) (blocked : BlockedSampler W i₁ b₁ μ₁ p₁ d₁ ρ₁ F₁ s₁)
    (en : IU11122.Enumerated V L) (old : OldInjections V j R.bits H)
    (mu : V.Map u V.omega R.bits) (ok : Routing V j u E) (A : V.obj) :
    ∃ w, W.mem w (R.old k) ∧ Excludes W W.empty W.one W.omega x₁ l₁ U' s₁ F₁
      (R.old L) (R.old A) (R.old u) (R.old E) (R.old H) w := by
  have sq : ProdSet V.toSets V.two V.omega j := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ip⟩ := ps
    exact ip.1
  have om := (lift_map R mu).1
  rw [lift_omega] at om
  obtain ⟨T,meas,read⟩ := wired_sampler Q rank lawW.1 unit lawW.2.1 (lifted_enum R en)
    om (carry_routing R sq mu ok) U' (R.old A)
  obtain ⟨a,ma,zero,cover⟩ := blocked.2.2 T meas
  obtain ⟨J,sub,small,avoid⟩ := free_pair_avoidance R P₀ P ps law arr refl lawW ma zero
  obtain ⟨d,md,bd⟩ := bounded_part cw nw sub (ZFCModel.trans small (small_omega cw))
  refine ⟨_,(lift_mem R _ _).mpr md,?_⟩
  intro h member clear clash
  obtain ⟨h,mh,rfl⟩ := (R.membership H _).mp member
  obtain ⟨mh,ih⟩ := (old _).mp mh
  have off : OffRows V j h J :=
    fun _ m _ _ r => (carry_clear R mh).mp clear _ m _ _ (bd _ r)
  obtain ⟨X,Y,Z,a,b,mX,mY,mZ,xdrv,ydrv,atX,hit,atZ,fval,run⟩ := clash
  rw [← lift_empty R] at xdrv
  rw [← carry_one R] at ydrv
  have dx := driven R P₀ arr sq mh ih ((two_iff V.laws _).mpr (.inl rfl)) ((Q.alg.1 _).mp mX) xdrv
  have dy := driven R P₀ arr sq mh ih ((two_iff V.laws _).mpr (.inr rfl)) ((Q.alg.1 _).mp mY) ydrv
  obtain ⟨_,ml⟩ := rank.1
  have ax := (unit _).mpr (rank_inside Q rank dx.1)
  have ay := (unit _).mpr (rank_inside Q rank dy.1)
  rw [← map_at ml atX] at hit fval
  have eq := (map_at ml atZ).trans (map_at mf fval).symm
  apply avoid _ mh ih off _ _ ⟨ax,ay,lawW.1.1.1,_,_,_,_,_,_,_,_,Q,rank,dx,dy,rfl,rfl⟩
  exact cover _ _ hit ay ((read X Y Z dx.1 dy.1 mZ (eq.symm ▸ (mf.2 _ ax).1) run).trans eq)

end
end IU11121.Spectra.FreshRows
