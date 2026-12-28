import IU13BNativeMSPackedRankDef

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

def WeakPackRead (M : ZFCModel.{0}) (x n l r z g : M.obj) :=
  ∃ a b c d v w t, a = M.ordered z g ∧ b = M.ordered z z ∧
    c = M.ordered n a ∧ d = M.ordered n b ∧ v = M.ordered c d ∧
    w = M.ordered r z ∧ t = M.ordered l w ∧ x = M.ordered v t

theorem weak_pack_read_exact {x n l r z g : M.obj} :
    WeakPackRead M x n l r z g ↔ x = PackNode M n l r z z z g := by
  exact ⟨fun ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,e⟩ => e,
    fun e => ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,e⟩⟩

theorem actual_weak_packed_rank_tree (M : ZFCModel.{0}) (π F O J θ : M.obj) :
    ∃ T, WeakPackedCode M π F O J θ T := by
  let U := M.power M.omega
  let Zero := M.singleton M.empty
  have zero : M.mem M.empty Zero := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨P,p⟩ := M.cartesian M.omega θ
  obtain ⟨X,x⟩ := M.cartesian Zero (M.power P)
  obtain ⟨Y,y⟩ := M.cartesian Zero Zero
  obtain ⟨L₀,l₀⟩ := M.cartesian M.omega X
  obtain ⟨L₁,l₁⟩ := M.cartesian M.omega Y
  obtain ⟨L,l⟩ := M.cartesian L₀ L₁
  obtain ⟨R₀,r₀⟩ := M.cartesian U Zero
  obtain ⟨R,r⟩ := M.cartesian U R₀
  obtain ⟨S,s⟩ := M.cartesian L R
  obtain ⟨T,t⟩ := M.cut S
    (push π (push F (push O (push J (push θ (push M.omega
      (push M.empty (push M.one (M.env M.two)))))))))
    (fun q => ∃ n l r g, WeakPackRead M (q 0) n l r (q 7) g ∧ M.mem n (q 6) ∧
      M.sub l n ∧ M.sub r n ∧ SupportMap M g n (q 5) ∧
      WeakPackedRanks M (q 1) (q 2) (q 3) (q 4) n l r g (q 7) (q 8) (q 9))
    (by unfold WeakPackRead SupportMap WeakPackedRanks WeakActiveIndex WeakKeyActive WeakStageKey Address; sets16410)
  change ∀ k, M.mem k T ↔ M.mem k S ∧ ∃ n l r g,
    WeakPackRead M k n l r M.empty g ∧ M.mem n M.omega ∧ M.sub l n ∧ M.sub r n ∧
    SupportMap M g n θ ∧ WeakPackedRanks M π F O J n l r g M.empty M.one M.two at t
  refine ⟨T,fun k => (t k).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,l,r,g,w,nw,ln,rn,gm,good⟩
    exact ⟨n,l,r,g,weak_pack_read_exact.mp w,nw,ln,rn,supportMap_iff.mp gm,good⟩
  · rintro ⟨n,a,b,g,rfl,nw,an,bn,gm,good⟩
    have gl : M.mem g (M.power P) := (M.laws.power_spec _ _).mpr (fun q qg => by
      obtain ⟨i,iw,rfl⟩ := gm.1 _ qg
      exact (p _).mpr ⟨_,_,M.omega_ord.1 _ nw _ iw,(gm.2 _ iw).1,rfl⟩)
    have au : M.mem a U := (M.laws.power_spec _ _).mpr (fun k ka => M.omega_ord.1 _ nw _ (an _ ka))
    have bu : M.mem b U := (M.laws.power_spec _ _).mpr (fun k kb => M.omega_ord.1 _ nw _ (bn _ kb))
    have lX := (x _).mpr ⟨_,_,zero,gl,rfl⟩
    have lY := (y _).mpr ⟨_,_,zero,zero,rfl⟩
    have ll := (l _).mpr ⟨_,_,(l₀ _).mpr ⟨_,_,nw,lX,rfl⟩,(l₁ _).mpr ⟨_,_,nw,lY,rfl⟩,rfl⟩
    have rr := (r _).mpr ⟨_,_,au,(r₀ _).mpr ⟨_,_,bu,zero,rfl⟩,rfl⟩
    exact ⟨(s _).mpr ⟨_,_,ll,rr,rfl⟩,n,a,b,g,weak_pack_read_exact.mpr rfl,nw,an,bn,
      supportMap_iff.mpr gm,good⟩

end IU13B1.NativeProjection
