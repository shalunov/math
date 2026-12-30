import IU13BMountLowerBranch
import IU13BNativeRule5RegisterHistoryNode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.RankClock.Rule5
variable {Clock K Tree θ Tower νL Pool Par Subtype High Cap : M.obj}

theorem alternating (M : ZFCModel.{0}) : ∃ d, HistoryMark.GStarBinaryClock M d := by
  have zero := M.laws.infinity.1.1
  have succ := M.laws.infinity.1.2
  obtain ⟨R,r⟩ := M.relate M.omega M.omega (M.env M.empty)
    (fun s => ∃ a, a = M.succ (s 0) ∧ s 1 = M.succ a) (by sets16410)
  obtain ⟨step,ms,g⟩ := select r (fun n hn => ⟨_,succ _ (succ _ hn),_,rfl,rfl⟩)
  have two n (nw : M.mem n M.omega) : M.app step n = M.succ (M.succ n) := by
    obtain ⟨_,rfl,h⟩ := g _ nw
    exact h
  obtain ⟨d,m,h⟩ := M.iterate ms zero
  have base := map_at m h.1
  have shift n (nw : M.mem n M.omega) :
      M.app d (M.succ n) = M.succ (M.succ (M.app d n)) :=
    (M.run_eval ms m h n nw).trans (two _ (m.2 _ nw).1)
  have bound : ∀ j, M.mem j M.omega → ∀ i a b c,
      M.atPair d i a → M.atPair d j b → c = M.succ a → M.mem i j → M.mem c b := by
    refine M.induct (M.env d) (fun v => ∀ i a b c, M.atPair (v 1) i a →
      M.atPair (v 1) (v 0) b → c = M.succ a → M.mem i (v 0) → M.mem c b) (by sets16410) ?_ ?_
    · exact fun _ _ _ _ _ _ _ h => (M.laws.empty_spec _ h).elim
    intro j jw ih i a b c ha hb e ij
    change M.atPair d (M.succ j) b at hb
    rw [←map_at m hb,shift _ jw,e]
    rcases (M.mem_succ _ _).mp ij with earlier|rfl
    · exact below_top (below_top (ih _ _ _ _ ha (m.2 _ jw).2 rfl earlier))
    rw [←map_at m ha]
    exact at_top _ _
  refine ⟨d,m,base,shift,fun i j iw jw ij => bound _ jw _ _ _ _
    (m.2 _ iw).2 (m.2 _ jw).2 rfl ij,?_⟩
  have cover : ∀ k, M.mem k M.omega → ∃ n a b, M.mem n M.omega ∧
      M.atPair d n a ∧ b = M.succ a ∧ (k = a ∨ k = b) := by
    refine M.induct (push d (M.env M.omega))
      (fun v => ∃ n a b, M.mem n (v 2) ∧ M.atPair (v 1) n a ∧ b = M.succ a ∧
        (v 0 = a ∨ v 0 = b)) (by sets16410) ?_ ?_
    · exact ⟨_,_,_,zero,(m.2 _ zero).2,rfl,.inl base.symm⟩
    rintro k _ ⟨n,a,_,nw,na,rfl,h⟩
    rcases h with rfl|rfl
    · exact ⟨_,_,_,nw,na,rfl,.inr rfl⟩
    exact ⟨_,_,_,succ _ nw,(m.2 _ (succ _ nw)).2,rfl,.inl (by
      change M.succ (M.succ _) = M.app d (M.succ n)
      rw [←map_at m na,shift _ nw])⟩
  intro k kw
  obtain ⟨n,_,_,nw,h,rfl,t⟩ := cover k kw
  exact ⟨_,nw,by rw [map_at m h];exact t⟩

end Arena
end IU13B1.Neeman
